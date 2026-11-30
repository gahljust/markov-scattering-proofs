# Planar scalar returns and four-reading identification

Lean proofs relating two finite Markov observation protocols to independently defined mathematical quantities.

1. On the specified positive kinematic slice, the expected return time in trace steps is one plus the planar cubic scalar tree amplitude multiplied by the slice scale to the power n−3, for every external multiplicity n ≥ 4. The tree amplitude is defined independently by a sum over planar trees. [Theorem and hypotheses](MarkovScattering/PlanarTrace.lean)
2. If a finite mixture with nonnegative weights and poles below one agrees with a single-pole response at 1/4, 1/2, 3/4 and 1, the two responses agree everywhere on their common domain. Every positive-weight pole equals the candidate pole. [Theorems](MarkovScattering/PositiveReturnCertificate.lean)

Prove2Me published the shared definitions and accepted all three Lean proofs for the four-reading result on November 29, 2026. [Shared definitions](https://prove2.me/theorems/60c80cff-ef3c-58c6-bcd3-d3e88354ff45) · [Single-pole response](https://prove2.me/theorems/5d6b308c-1526-54b1-9603-860550a09310) · [Support identification](https://prove2.me/theorems/e6c8ea57-75e5-5554-8353-c19c1336b1ec) · [Agreement at all settings](https://prove2.me/theorems/f7191f49-be5a-5805-a1a5-86c6a3f4f0b4)

Justin Gahley set the research questions and directed the project. Claude and OpenAI Codex agents developed the mathematical arguments, wrote the software, and formalized the proofs in Lean. Lean checks the stated implications. The kinematic associahedron and its scalar-amplitude interpretation are prior work by Arkani-Hamed, Bai, He and Yan. [Scattering forms and the positive geometry of kinematics](https://arxiv.org/abs/1711.09102)

Use the pinned Lean 4.33.1 toolchain. Provision the Mathlib dependencies from the lockfile, then run the following in the extracted directory.

~~~sh
lake exe cache get
lake build
lake env lean --trust=0 Check.lean
~~~

The standalone Python tool computes exact expectations for count-dependent observations of a symmetric Pólya urn. Run the command below for a direct comparison with exhaustive enumeration and a six-label example that takes 1,287 count evaluations for 1,679,616 possible histories.

~~~sh
python3 -B tools/count-state-compression/verify.py
~~~

Project sources are released under the [Apache License 2.0](LICENSE). Lean and Mathlib are upstream dependencies.
