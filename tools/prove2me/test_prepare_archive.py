"""Exercise the archive-to-sender handoff in a private temporary queue."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from prepare_archive import Backlog, run
from proof_queue import read


class PreparationTest(unittest.TestCase):
    def test_restart_skips_rejected_candidate_and_queues_the_next(self):
        with tempfile.TemporaryDirectory() as temp:
            store = Backlog(Path(temp))
            store.seed()
            samples = store.db.execute("SELECT name,candidate FROM items WHERE phase='ready_to_prepare' ORDER BY priority,name LIMIT 2").fetchall()
            bad, good = (r['name'] for r in samples)
            with store.db:
                store.db.execute('DELETE FROM items WHERE name NOT IN (?,?)', (bad,good))
                store.db.execute("UPDATE items SET phase='checking' WHERE name=?", (bad,))
            def compile_row(candidate):
                name = candidate['declaration']
                if name == bad:
                    raise ValueError('Local kernel type differs')
                return {'theorem_name':name, 'preamble':'import Mathlib\n', 'formal_statement':f'theorem {name} : True := by sorry',
                        'solution':'theorem solution : True := True.intro','requires':[], 'kernel_signature':'private test diagnostic'}
            prose = {'theorem_title':'Test', 'natural_language_statement':'A test statement.', 'explanation':'A test proof.'}
            with patch('archive_port.Porter') as porter, patch('archive_metadata.metadata', return_value=prose), patch('prepare_archive.Matches') as matches:
                porter.return_value.port.side_effect = compile_row
                matches.return_value.find.return_value = None
                run(store)
            self.assertFalse(store.trigger.exists())
            self.assertEqual(store.stats(),{'preparation_review':1,'queued':1})
            self.assertIn('Local kernel type differs',(store.root/'review.tsv').read_text())
            self.assertNotIn('kernel_signature',read(store.queue.work/(good+'.json')))
            store.seed()
            self.assertEqual(store.db.execute('SELECT phase FROM items WHERE name=?',(good,)).fetchone()[0],'queued')
            store.db.close()


if __name__ == '__main__':
    unittest.main()
