# Serre intersection multiplicity: partial formalization

Contributor: uwu9039, working with Codex and Gemini. This source snapshot accompanies the Left to Solve team's notes on SerreMultiplicityConjectures.intersectionMultiplicity_nonneg. The general parent problem remains open in this work.

ThreeDimCompleteVanishing.lean proves strict-dimension vanishing for prime quotients with finite-length tensor product over complete regular local rings of dimension at most three. UnramifiedVanishing.lean covers the equicharacteristic and unramified cases in arbitrary dimension. HypersurfaceLiftVanishing.lean and HilbertBurchTheorem.lean give liftable cases. AuslanderBuchsbaum.lean supplies factoriality and regularity after localization.

Use the google-deepmind/formal-conjectures checkout at 9097e2f90e66 and its pinned Mathlib with Lean 4.33.1. Build FormalConjecturesForMathlib.RingTheory.IntersectionMultiplicity there. Put this source directory on LEAN_PATH and compile the local imports in dependency order using lake env lean with --root and -o for each module. The source files retain credits for reused project proofs. The recorded Lean audits of the main results use propext, Classical.choice and Quot.sound.

Project: https://github.com/lefttosolve2/open-math-agents
Project source baseline: 04aa2e7b7a01bea3562f93fee7928a38248ba811
Team notes: 978761, 987457, 997390, 1006222, 1059027.
