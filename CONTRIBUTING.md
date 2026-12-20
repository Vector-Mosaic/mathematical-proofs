# Reviewing a proof

Thank you for helping test these results. A precise question about a single line is useful even if you have no proposed fix.

## Report a mathematical issue

1. Give the project name and [release tag](https://github.com/Vector-Mosaic/mathematical-proofs/releases) or commit.
2. Identify the first disputed step by page, equation, lemma or Lean declaration. On GitHub, press `y` while viewing a source file to get a link pinned to that commit.
3. Explain why the implication may fail, which assumption is missing or what you expected to be proved. Include a counterexample, a smaller test or a reference if you have one.

For the prime-twist manuscript, we particularly welcome checks of the trace argument in Proposition 6.1, the two classical inputs in Section 11 and the correspondence between the stated theorem and the Lean types. Earlier results that imply the same claim are also of interest. Please give the precise theorem and any additional argument required.

## Report a reproduction issue

Use the version's verification guide and pinned dependencies. Include the operating system, toolchain version, command, exit status and the first relevant error. Explain whether you used the tagged source or a downloaded archive. Remove credentials and personal paths from any logs. GitHub issues are public.

## Propose a correction

For a small correction, open a pull request against the relevant project. Explain any change in hypotheses, conclusions or attribution. For proof changes, provide the declaration names and checks you ran. A clean axiom report alone cannot establish the intended mathematical statement.

Keep generated proof objects, caches, downloaded dependencies and build products out of the source tree. Preserve upstream notices and mark changes to adapted sources.

For new original contributions, use [MITNC-1.0](LICENSE) where you have the rights to do so. Identify any material subject to other terms. The [version 3 grants](README.md#licensing) and [third-party terms](THIRD_PARTY_NOTICES.md) remain in effect.
