# Fingerprints of the published inputs

The numerical target comes from Lawrence Sarsam's conditional paper (Version 1, 10 December 2026). The [Hexagon v1 PDF](https://hexagonmath.org/pdf/2612.01758v1) and the six files from [Zenodo 25050637](https://doi.org/10.5281/zenodo.25050637) were checked before formalisation. Extracted page text differed only in the first-page Hexagon identifier. The table records the original bytes, followed by other source materials. For the current software use the [distribution manifests](DISTRIBUTION.md).

| File | SHA-256 |
|---|---|
| Hexagon v1 PDF | ce152ece794fc02da45d850a2f894bd2fb77a861d8807283ec07669f2aa496ec |
| main.pdf | 722e755c0b7df172eca69da34b6e5cc729838a32ed1915c340d65baeab6a5738 |
| main.tex | ec90fdd55fcbfeff279b750f334be60c3cdc55a760ee8dc9e5e108beb6b2089a |
| verify.py | 04d2ca7fe8ff0c5f580acab5fdb0a3dc22076dbefa99b60e941878e16ee60c10 |
| README.md | 0865f764bd48ff9dbf30703cfcb0f4d52b306123e3bddc7d529a586a691cc282 |
| main.bbl | 6851f9b28e98ab6cad4c7b1b3c2eb9a32404acdc16dd84fc6ee990ed58905bff |
| references.bib | 9578b879f22f513c24d9726edb18837155792a51c24eb91ec6b5aa2fc48220d5 |
| [Alpöge archive](https://alpo.ge/statements_only.tar.gz) | 8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796 |
| VojtaConjecture.lean | 85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd |
| EffectiveMordell.lean | ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a |
| [Sato v1](https://hexagonmath.org/pdf/2612.00964v1) | cbfe0a499d8894ec935e4459ff5fa2a88943008b9dd1c4e0617aae773d9dca77 |
| [Sato v2](https://hexagonmath.org/pdf/2612.00964v2) | 1dee8e1087912d4430cfbf8de2603cce56dcc2a556bc80a3ce3c884be8af6d88 |

In the Version 1 source directory from Zenodo, `python verify.py --sources statements_only.tar.gz sato-v1.pdf` succeeded with the Alpöge archive and Sato v1 PDF identified above. The three chart tuples (degree, coefficient 1-norm, content, primitive norm) were (8,23552,64,368), (8,1264,4,316), (8,96,4,24). This is an independent calculation, outside the Lean proof.
