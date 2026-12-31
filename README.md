# Lifting mod p Galois representations over global fields

Yufan Luo · [arXiv:2612.44356](https://arxiv.org/abs/2612.44356) · **Lake port in progress**

The current Comparator target is Theorem 1.1 for global function fields of characteristic different from p. It asks for a continuous lift over a finite extension of the fraction field of the Witt vectors, with finite ramification. See [the independent statement](Challenge.lean) and [its proof](Solution.lean). The challenge has one intentional placeholder. No registration or successful build is claimed.

With elan and Git installed, run:

    lake exe cache get
    lake build

[Source archives](https://github.com/yufanluo-math/yufanluo-math.github.io/tree/9a09724d0933893b73dca891d75b1e9967994fde/files/global-field-lifting) include the separate number field proof (15 source generators, pending Lake integration). The equal-characteristic argument uses an explicit literature hypothesis. Neither is part of this comparison.

Original contributions © 2026 Yufan Luo, [CC BY-SA 4.0](LICENSE). Third-party material remains under its own terms. See [notices](Proof/NOTICE), [upstream license](Proof/LICENSE) and individual headers. The original [manifest](Proof/manifest.json) records pre-port hashes. The port updates module visibility, options, toolchain and packaging with Codex assistance.
