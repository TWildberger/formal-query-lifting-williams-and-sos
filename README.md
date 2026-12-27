# Query-to-Communication Gadget Lifting, Williams ACC0-to-Polynomial CAPP Compiler, Barrier Separation, and Sum-of-Squares Pseudo-Expectation Soundness

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)

Zero-`Mathlib`, choice-free pure-`Init` **Lean `v4.36.0`** formalization (`0 sorry` outside `Challenge.lean` stubs, `0 Classical.choice`, `0 native_decide`, `0 Nat.sub`, `permitted_axioms = ["propext", "Quot.sound"]`), verified across all **7 independent Lean 4 kernels** (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `lean4lean --import`, `nanoda_bin`, `con-leche --verified`, `con-ron --verified`).

- **Pillar A (`GadgetLifting` — Query-to-Communication Lifting & Fooling Sets):** Constructive Boolean decision trees (`DTree`), block sensitivity vs. decision-tree depth (`bs_le_depth`), rectangle decomposition rank upper bounds from deterministic communication protocols (`protocol_rank_bound`), fooling-set lower bounds with concrete tight `4 × 4` block-equality witness (`fooling_set_le_rectRank`), general `SimulationCert`-backed query-to-communication lifting (`gadget_lift : queryDepth f * H.scale ≤ cost P`), concrete inhabited 2-bit `NEQ_2` lifting over `OR_n` (`neq2_or_concrete_gadget_lift`), and `K31` rejection of degenerate `0`-bit constant gadget lifting (`k31_constant_zero_bit_gadget_lift_rejected`).
- **Pillar B (`WilliamsCompiler` & Honest Meta-Complexity Barrier Separator):** Constructive `SymPlus` (`ACC^0` -> symmetric-plus-AND) to multilinear polynomial compiler over `{0,1}^n` (`sym_eval_poly_int_exact`, `sym_eval_correct`), quantitative resource-savings `FastSATCompiler` -> `CAPPWitness` (`compile_capp`), explicit non-vacuity (`compiler_nonvacuous`), `K32` rejection of exponential-blowup compilation (`k32_exponential_blowup_compiler_rejected`), and constructive proof that Williams-style `FastSATCompiler` premises do **not** force Razborov–Rudich `1/q`-largeness (`fast_sat_compiler_does_not_force_largeness`).
- **Pillar C (`SoSPseudoExpectation` — Choice-Free Sum-of-Squares Lower Bounds):** Denominator-cleared integer `LDL^T` Gram factorization certifying $\widetilde{\mathbb{E}}[q^2] \ge 0$ (`gram_ldlt_certifies_sos_square_nonneg`), general degree-bounded Positivstellensatz / Sum-of-Squares refutation impossibility (`pseudoExpect_sos_refutation_impossible`), and concrete 3-spin XOR-2 degree-2 pseudo-expectation lower bound paired with `K34` negative-pivot rejection (`parity_xor2_degree2_sos_and_negative_pivot_witness`).

## Build & Multi-Kernel Verification

```bash
lake build Challenge Solution Audit
lake env leanchecker --fresh Solution
```
