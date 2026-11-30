# Markov scattering and positive geometry in Lean

69 accepted proofs, 24 published definitions and 1 open theorem card in this catalog. The proof count includes one corollary contributed to an existing community card. [All results and verification receipts](catalog/prove2me.md)

* **[Planar scattering at every multiplicity](https://prove2.me/theorems/77f4cc2d-4a7e-51de-9231-58c21cf6fc21).** For every n ≥ 4 on the specified positive kinematic slice, the mean first return recovers the planar cubic scalar tree amplitude, defined independently as a sum over trees.
* **[Measured particle families](https://prove2.me/theorems/016a1f9b-874a-5b4e-ba28-1b3709a6e827).** The specified charge and colour observations classify the four blocks of the finite D5 rest model under its covariance assumptions.
* **[The 3+1-dimensional mass shell](https://prove2.me/theorems/cb4fd0e5-129d-5558-99b7-f71cb47a4f08).** For the uniform axial two-phase velocity-jump model, a positive eigenpair exists exactly on the future mass shell.
* **[Gluing channel data](https://prove2.me/theorems/a241d6ac-89cf-56ae-b141-06a30cd284e9).** For three or more channel hyperplanes over a field with every three normals independent, polynomial restrictions fit one global numerator exactly when they agree on every pairwise intersection in the stated ideal sense.
* **[Chebyshev chamber geometry](https://prove2.me/theorems/9304f34e-b50f-59a4-9e78-c804d65eb84e).** Two expressions for the proposed numerator agree at every supported degree. Local residue identities are also checked. A full canonical-form theorem would additionally identify and orient each chamber boundary.
* **[Two-loop photon-exchange ordering](https://prove2.me/theorems/2c15f237-64f6-5a43-b0fa-354dd0eca405).** For a relabeling-invariant evaluation, the pure three-photon exchange sum for two distinguishable charged lines reduces to six relative orders. A full two-loop Møller spin amplitude also needs the other diagrams, identical-electron exchange and spin projection.
* **[Møller soft-bin correction](https://prove2.me/theorems/7ce5a1d3-c29f-58f2-880a-6ad480681b17).** Under a common leading soft reweighting, a pairwise expression gives the surviving asymmetry coefficient in a finite bin.
* **[A regulated loop example](https://prove2.me/theorems/4d34f092-fbae-51b5-a896-150b190a73ea).** In the four-dimensional massive Euclidean scalar bubble, subtracting the zero-external-momentum integrand makes the difference absolutely integrable.

The [original Lean 4.24 library](original-lean-4.24/) contains all 353 research modules with the original Lake lockfile. The [catalog](catalog/) indexes the 2,658 named theorem candidates and the written and computational work across the four projects. A catalog entry records available material and carries no Prove2Me verdict.

The [Møller soft-bin theorems](MarkovScattering/MollerSoftBin.lean) use a common multiplicative soft rate as input. They establish cancellation at fixed kinematics and express the surviving finite-bin coefficient as a pairwise sum over variations of the hard asymmetry and radiator. Hard two-loop amplitudes and radiative event migration require additional calculations.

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

Project Lean sources are released under the [Apache License 2.0](LICENSE). The [selected workbench documents](geometry-sources/) retain their GPLv3 license and source acknowledgments. Lean and Mathlib are upstream dependencies.
