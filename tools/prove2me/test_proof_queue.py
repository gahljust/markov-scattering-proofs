"""Offline regression checks for partial rejection, throttling and restart."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from proof_queue import APIError, FIELDS, MATHLIB, Queue, digest, read, write


class ProofQueueTest(unittest.TestCase):
    def setUp(self):
        area = tempfile.TemporaryDirectory()
        self.addCleanup(area.cleanup)
        self.queue = Queue(Path(area.name))

    def item(self, name):
        row = dict.fromkeys(FIELDS, 'test')
        row.update(theorem_name=name, solution='test', explanation='test')
        file = self.queue.work / (name + '.json')
        state = {'name': name, 'payload_sha256': digest(row)}
        write(file, row)
        write(self.queue.receipts / file.name, state)
        return file, row, state

    def test_rejection_does_not_block_next_proof(self):
        a, b = (self.item(n) for n in ('A', 'B'))
        reply = {'jobs': [{'name': 'B', 'job_id': 'jb'}], 'errors': [{'name':'A', 'message':'invalid statement'}]}
        with patch('proof_queue.request', return_value=reply):
            self.queue.batch([a, b], None)
        self.assertIn('invalid statement', read(self.queue.review/'A.json')['reason'])
        api = [{'status':'PUBLISHED', 'theorem_id':'tb'},
               {'theorem_name':'B', 'mathlib_rev':MATHLIB, 'status':'Open'},
               {'submission_id':'sb'}, {'status':'SKETCH_ACCEPTED', 'theorem_id':'tb'},
               {'status':'ACCEPTED','theorem_id':'tb'}]
        with patch('proof_queue.request', side_effect=api):
            for _ in range(3):
                Queue(self.queue.area).step(None)
        self.assertEqual(read(self.queue.receipts/'B.json')['proof_status'], 'ACCEPTED')
        self.assertFalse(list(self.queue.work.glob('*.json')))

    def test_throttling_resets_intent_but_ambiguous_post_is_not_repeated(self):
        item = self.item('C')
        with patch('proof_queue.request', side_effect=APIError('submit-problem', 429)), self.assertRaises(APIError):
            self.queue.batch([item], None)
        self.assertFalse(read(self.queue.receipts/'C.json').get('posting'))
        with patch('proof_queue.request', side_effect=TimeoutError()), self.assertRaises(TimeoutError):
            self.queue.batch([item], None)
        with patch('proof_queue.request') as api:
            Queue(self.queue.area).step(None)
            api.assert_not_called()
        self.assertIn('Unconfirmed POST',read(self.queue.review/'C.json')['reason'])

    def test_proof_rejection_preserves_error_and_ids(self):
        file, row, state = self.item('D')
        state.update(theorem_id='td',submission_id='sd')
        with patch('proof_queue.request', return_value={'theorem_id':'td','status':'REJECTED','error_message':'type mismatch'}):
            self.queue.advance(file,row,state,None)
        review = read(self.queue.review/file.name)
        self.assertEqual(review['reason'],'type mismatch')
        self.assertEqual(review['receipt']['submission_id'],'sd')
        self.assertEqual(review['payload'],row)


if __name__ == '__main__':
    unittest.main()
