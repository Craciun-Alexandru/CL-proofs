# Comparator challenges

For each main result there is a *challenge module* `<Name>.lean` with the statement alone
(proof `sorry`) and a configuration `<Name>.json`. A challenge module imports only Mathlib and
the modules in `Defs/`, which contain the definitions the statements use and nothing else, and
which themselves import only Mathlib. **These files are what a reader has to trust**: if a
challenge says what the paper says, the comparator guarantees that the library proves it. This
folder is the only place in the repository where `sorry` is allowed, and the library never
imports it.

The definitions in `Defs/` and the statements are copies of the library's own text, produced by
`../../tools/make_challenges.sh`; the comparator checks that every constant a statement depends
on is identical in the challenge and in the library. Running the script from `lean/`
reproduces every file of this folder except this README. `MonomialCount` also states
`monomial_count_of_le` and copies the definition `headArch`: in the library the statement of
`monomial_count` refers to the proof of `q < h + 1` created with `monomial_count_of_le`, which
precedes it in the same file, so a challenge without it does not match. For the same reason
`MonomialCountPaper` also states the upper bound `lieRank_add_card_hidden_head_le_of_form` and
copies `headArch`, and `ConvKernel` states `zero_mem'`, `finite_P` and `zero_mem_P`, to whose
proofs the definition `toReadArch` and the instance of a finite type on the positions refer. In the
same way `Glue` states `weight_add`, `weight_smul`, `bias_add`, `bias_smul`, `weight_zero` and
`bias_zero`, to which the definition `later` refers, and `MainConv` states `zero_mem'`, `finite_P` and
`zero_mem_P` as `ConvKernel` does. A definition whose library module differs from that of
another definition of the same challenge goes into its own module of `Defs/` when both contain
the same auxiliary proof, since the comparator otherwise finds the auxiliary constants
different. For this reason the composition of blocks of `MainGlueBlocks` is kept in
`Defs/Chain.lean` and the pooled network of `MainConv` in `Defs/ConvPool.lean`, following the
library's modules, and for the same reason `paramOf` (`Defs/ParamOf.lean`), `BalanceComplete`
(`Defs/BalanceComplete.lean`) and the two graphs of `dag-ex:three` (`Defs/DagExOne.lean`, `Defs/DagExTwo.lean`) have
modules of their own, and the two parts of `dag-ex:three` are two challenges. `AppRemAffine` copies
`balLaw` and `lawUV`, which the statements do not use, because the definition `lawPaper` refers to
an auxiliary proof created with `lawUV`; `AppProse` states `isInput_vIn`, to whose proof the
definition `xIn` refers. The definitions of the unit of `AppShared` are in
`Defs/SharedUnit.lean`. The recurrent form of `arch-lem:shared`
(`Appendix.SharedRec.inner_zeta_gradient_comp`) is not a challenge: the recurrent part `zetaW`
of the vector `ζ_k` refers to an auxiliary proof created with `etaₗ`, which is in
`Defs/Recurrent.lean`, and a copy of `zetaW` in another module creates its own.

| Challenge | Paper | Library declaration(s) |
|---|---|---|
| `ClassificationH` | `prop:classH`, `app-prop:classH` | `propertyH_iff_powerAbout_or_exp`, `analytic_propertyH_iff` |
| `OneLawPerNeuron` | `thm:H`, `app-thm:H`, `dag-prop:H` | `Graph.isLaw_Lambda`, `Graph.linearIndependent_gradient_Lambda` |
| `CompletenessFromKernel` | `prop:kernel`, `app-thm:M` | `Family.IsLaw.exists_eq_comp_of_kernel_eq_span` |
| `MonomialPartA` | `app-thm:monomial` (A), with `h ≥ 2` and `d_0, …, d_{h−1} ≥ 2` (earlier proof) | `layered.monomial_partA` |
| `MonomialSeveralOutputs` | `app-m-thm:ext` (i), with `h ≥ 2` (earlier proof) | `layered.monomial_several_outputs_general` |
| `MonomialCount` | `thm:monomial`, `eq:excess` (earlier proof); also the form `monomial_count_of_le` with the lower bounds of part (A) as hypotheses | `layered.monomial_count`, `layered.monomial_count_of_le` |
| `MonomialBias` | `app-m-thm:ext` (ii) | `layered.monomial_bias` |
| `MonomialCaseM` | `app-thm:monomial` (A) with `h ≥ 1` and `d_0, …, d_{h−2} ≥ 2`; `app-m-thm:ext` (i) with `h ≥ 1`; `app-thm:monomial` (B) for `1 ≤ q < h`; `thm:monomial`, `eq:excess` (the paper's argument, case (M) of `app-m-prop:main`) | `layered.monomial_partA_unified`, `layered.monomial_several_outputs_unified`, `layered.monomial_partB_unified`, `layered.monomial_count_unified` |
| `MonomialCountPaper` | `app-thm:monomial` (B) for `1 ≤ q < h` and for `q = 0`, its upper bound `K(θ) + S_head ≤ D_head` at every parameter, and `thm:monomial`, `eq:excess`, all by the paper's argument (lower bound by `app-m-lem:factor`). The statements of `monomial_partB_paper` and `monomial_count_paper` coincide, up to the name, with those of `monomial_partB_unified` and `monomial_count_unified` (challenge `MonomialCaseM`), whose proofs pass from the head to the network by the earlier argument | `layered.lieRank_add_card_hidden_head_le_of_form`, `layered.monomial_partB_paper`, `layered.monomial_partB_zero_paper`, `layered.monomial_count_paper` |
| `CaseS` | case (S) of `app-m-prop:main` for the polynomial network `(1, d_1, …, d_{h−1}, 1)`: `K ≥ D − (S − d_1)` | `layered.exists_le_lieRank_add_of_poly` |
| `NoWidthOne` | `pt-sec`, "No inner layer of width one", for `d_0 = d_h = 1` | `layered.noLaw_noWidthOne_main` |
| `NoBiasPoly` | `app-thm:analytic` for polynomials without biases, by the paper's argument (`pt-sec`): `σ` a polynomial of degree `r ≥ 2`, not a monomial, every layered architecture with `h ≥ 2`: full rank at some parameter, on a dense open set, and no nonconstant `C¹` law | `layered.exists_fullRank_withoutBiases_unified`, `layered.generic_withoutBiases_unified`, `layered.noLaw_withoutBiases_unified_main` |
| `AnalyticProved` | `thm:analytic`, **only** the cases proved without hypothesis: `tanh`, sigmoid, `sin`, rational `σ`, and with biases the relation `P₂σ' + P₁σ + P₀ = 0` | `AnalyticStatement.fullRank_tanh`, `fullRank_sigmoid`, `fullRank_sin`, `noLaw_tanh`, `fullRank_rational`, `fullRank_of_relation` |
| `AnalyticNonPoly` | `app-thm:nonpoly` (statement) and `app-thm:analytic` for every real-analytic `σ` which is **not a polynomial** (`¬ IsPoly σ`, definition copied into the challenge), with and without biases, and no `C¹` law | `AnalyticStatement.withBiases_nonPoly`, `withoutBiases_nonPoly`, `noLaw_withBiases_nonPoly`, `noLaw_withoutBiases_nonPoly` |
| `AnalyticDepthTwo` | `thm:analytic` / `app-thm:analytic` for networks with **one hidden layer** `(d_0, d_1, d_2)`, every real-analytic `σ` with exactly the hypotheses of `withBiases` / `withoutBiases`: full rank at some parameter, on a dense open set, and no `C¹` law, with and without biases | `AnalyticStatement.withBiases_two`, `withoutBiases_two`, `generic_withBiases_two`, `generic_withoutBiases_two`, `noLaw_withBiases_two`, `noLaw_withoutBiases_two` |
| `AnalyticMain` | `thm:analytic` / `app-thm:analytic` **in full** for layered networks: every real-analytic `σ`, every architecture with `h ≥ 2`, with biases (not constant, no (H)) and without biases (not affine, no (H₀)): full rank at some parameter, on a dense open set, and no `C¹` law | `AnalyticStatement.withBiases_main`, `withoutBiases_main`, `generic_withBiases_main`, `generic_withoutBiases_main`, `noLaw_withBiases_main`, `noLaw_withoutBiases_main` |
| `NonPolyBiased` | `app-thm:nonpoly` with biases, by the paper's argument: `σ` analytic, not a polynomial (`IsPoly` copied into the challenge), not `c e^{γz}` (respectively without (H)), `h ≥ 2`: no nonconstant `C¹` law on a connected open set | `NonPoly.noLaw_withBiases_nonPoly_notExp`, `NonPoly.noLaw_withBiases_nonPoly_unified` |
| `NonPolyUnbiased` | `app-thm:nonpoly` without biases, by the paper's argument: `σ` analytic, not a polynomial (`IsPoly` copied into the challenge), `h ≥ 2`: no nonconstant `C¹` law on a connected open set | `NonPoly.noLaw_withoutBiases_nonPoly_unified` |
| `AnalyticUnified` | `app-thm:analytic` in the form about `C¹` laws and in the rank forms, assembled from the proofs of Appendices C and E; the statements are those of `noLaw_withBiases_main`, `noLaw_withoutBiases_main` in `AnalyticMain` | `AnalyticStatement.noLaw_withBiases_unified`, `noLaw_withoutBiases_unified`, `withBiases_unified`, `generic_withBiases_unified`, `withoutBiases_unified`, `generic_withoutBiases_unified` |
| `KernelAnalytic` | `app-thm:kernel` (a), every DAG, with and without biases (the condition on `1, σ, σ'` is copied into the challenge) | `Graph.kernel_eq_bot_generic_of_indep3`, `Graph.IsLaw.eq_of_indep3` |
| `KernelExp` | `app-thm:kernel` (b) with biases, every DAG: `N(θ) = span{ζ_v}` at a generic parameter; every law is locally a function of the `Λ_v` | `Graph.kernel_eq_biasedZetaSpan_generic_exp`, `Graph.IsLaw.exists_eq_comp_Lambda_exp` |
| `KernelPower` | `app-thm:kernel` (c), every DAG: `N(θ) = span{ζ_v}` for almost every `θ ∈ U` (the set `U` is copied into the challenge) | `Graph.ae_kernel_eq_span_zeta_power_of_case` |
| `PowerUNull` | `app-thm:kernel` (c), last clause: the complement of `U` is a null set if `c_+c_− ≠ 0` (the set `U` is copied into the challenge); `N(θ) = span{ζ_v}` for almost every `θ` of the parameter space | `Graph.volume_compl_powerU`, `Graph.ae_kernel_eq_span_zeta_power_of_ne_zero` |
| `KernelRational` | `app-thm:kernel` (d), layered networks, `h ≥ 1`; the statement twice, by the paper's proof by poles and by another argument (see `../README.md`) | `layered.kernel_eq_bot_generic_rat_poles`, `layered.kernel_eq_bot_generic_rat` |
| `KernelList` | `app-s-cor:list`, every DAG, with and without biases: tanh, sigmoid, sin, softplus, Swish, SiLU, Mish, GELU (the activations are copied into the challenge) | `Graph.kernel_eq_bot_generic_tanh`, …, `Graph.kernel_eq_bot_generic_gelu`, `Graph.IsLaw.eq_tanh`, …, `Graph.IsLaw.eq_gelu` (sixteen theorems) |
| `Complete` | `thm:complete` (rank form and "every `C¹` law is locally a function of the balances"); `app-thm:kernel` (b) without biases, layered networks: no nonconstant law | `complete_main`, `complete_laws_main`, `expThm_b_noLaw` |
| `KnownTwo` | `app-s-cor:list` for softplus, SiLU, Swish, Mish, GELU on layered networks with `h ≥ 2`, with or without biases: `N(θ) = 0` off a proper analytic subset and no law (earlier proof; the activations and the conclusion `KnownTwo` are copied into the challenge) | `DeepKernel.known_two_softplus`, `known_two_swish`, `known_two_silu`, `known_two_mish`, `known_two_gelu_holds` |
| `ModuleBound` | `dag-prop:module` (b) for `σ = z^r` without biases, in the form `K + S + m ≤ D` with `m` the number of private modules (the form with `Σ val(B_i)` is `Graph.lieRank_add_card_hidden_add_sum_val_le`, not a challenge) | `Graph.lieRank_add_card_hidden_add_moduleNumber_le` |
| `Skip` | `dag-thm:skip`, rank form, `h ≥ 2` (the definition `skipLayered` is copied into the challenge) | `skipLayered.skip` |
| `OneLayer` | `prop:onelayer`: `(d, m, 1)` with biases, `σ` analytic and not rational with `P₂σ' + P₁σ + P₀ = 0`, `P₁, P₂ ≠ 0` (`R = −P₂/P₁`, `Q = −P₀/P₁`): a nonconstant `C¹` law on a connected open set forces `P₂ = −(pX + q)P₁`, `P₀ = 0` and (H) with `r = 1`; the contrapositive form (`RelData` and `Indep2` are copied into the challenge) | `OneLayer.onelayer_dm`, `OneLayer.onelayer_noLaw` |
| `Wide` | `prop:wide`: `(1, m, 1)` without biases, `σ(z) = z² + z`: `K = 2m` at every parameter with vanishing output weights and distinct nonzero input weights; full rank at some parameter (the vertices `vIn`, `vHid`, `vOut` are copied into the challenge) | `Wide.lieRank_eq_finrank`, `Wide.exists_lieRank_eq_finrank` |
| `OnePower` | `prop:onepower`: `σ = z^r`, `r ≥ 2`, `(d_0, m, 1)` without biases, `d_0 ≥ 2`: `K ≥ m d_0` at some parameter, `K + S ≥ D` at some parameter, `K + S = D` at a generic parameter | `OnePowerProp.exists_mul_le_lieRank`, `OnePowerProp.exists_le_lieRank`, `OnePowerProp.monomial_partA` |
| `ConvChannelLaw` | `prop:shared`: convolutional networks with per-channel linear maps between the levels (the model is in `Defs/Conv.lean`): one law `Λ_{m,c}` per hidden channel, with (H) and biases or (H₀) without biases; independence of the laws; `dim N(θ) ≥` the number of hidden channels (`Λ_{m,c}` and `ζ_{m,c}` are copied into the challenge) | `Conv.Arch.isLaw_Lambda`, `isLaw_Lambda_withBiases`, `isLaw_Lambda_withoutBiases`, `linearIndependent_zeta`, `linearIndependent_zeta_of_out`, `linearIndependent_gradient_Lambda`, `card_hidden_le_finrank_kernel` |
| `Recurrent` | `thm:recurrent`: one recurrent hidden layer (the model is in `Defs/Recurrent.lean`): the laws `Λ_k` with (H); no law without (H), resp. (H₀); with (H) and biases, resp. `σ = z^r`, `d_0 ≥ 2` without biases, the gradient of every law lies in the span of the `∇Λ_k` at a generic parameter | `Recurrent.isLaw_Lambda`, `Recurrent.linearIndependent_gradient_Lambda`, `Recurrent.noLaw_withBiases`, `Recurrent.noLaw_withoutBiases`, `Recurrent.complete_withBiases`, `Recurrent.complete_withoutBiases_pow` |
| `ConvKernel` | `thm:conv` (b), (c): convolutional networks without padding, with strides and windows containing `0` (`ConvBox` and its reading architecture are copied into the challenge; reading architectures, the network with a shared last layer, `ζ_{m,c}` and `Λ_{m,c}` are in `Defs/ConvBox.lean` and `Defs/ConvLaw.lean`): (b) `N(θ) = 0` at a generic parameter for `1, σ, σ'` independent over the polynomials or `σ` rational and not a polynomial, and every law on a connected open set is constant; (c) for `σ = c e^{γz}`, with biases `N(θ) = span{ζ_{m,c}}` at a generic parameter, of dimension the number of hidden channels, and every law is locally a `C¹` function of the `Λ_{m,c}`, without biases `N(θ) = 0`; the statements about `N(θ)` also for a last layer shared by all positions | `Conv.ConvBox.kernel_eq_bot_generic_indep3`, `kernel_eq_bot_generic_rat`, `IsLaw.eq_of_indep3_or_rat`, `kernel_eq_span_generic_exp`, `kernel_eq_bot_generic_exp`, `IsLaw.exists_eq_comp_Lambda_exp`, `kernel_eq_bot_generic_shared_indep3`, `kernel_eq_bot_generic_shared_rat`, `kernel_eq_span_generic_shared_exp`, `kernel_eq_bot_generic_shared_exp`; also `zero_mem'`, `finite_P`, `zero_mem_P` |
| `Drift` | `prop:drift` and `arch-lem:shared` on a DAG: `⟨ζ_v, ∇_θ g(f_θ(x))⟩ = (∂g/∂a_v) Δ(u_v)`; the drift `d/dt Λ_v(θ(t))` along gradient flow and its integrated bound; the defects of softplus, GELU, SiLU and of a rescaled activation (the defect, the perturbed forward pass, the derivative with respect to an activation, the loss and the activations are copied into the challenge) | `Drift.inner_zeta_gradient_comp`, `inner_zeta_field_eq`, `hasDerivAt_Lambda_flow`, `abs_Lambda_flow_sub_le`, `defect_softplusβ`, `defect_softplusβ_eq_neg_binEntropy`, `defect_softplusβ_mem`, `abs_defect_softplusβ_le`, `defect_softplusβ_zero`, `defect_rescale`, `defect_rescale_one`, `defect_gelu`, `defect_gelu_mem`, `defect_gelu_sqrt_two`, `defect_silu`, `defect_silu_mem` |
| `FiniteInputs` | `rem:finite`: for analytic vector fields, for a family with analytic fields, and for a network with a real-analytic activation, a finite set of indices (inputs) gives the maximal rank on an open dense set of full measure (`LieSpan`, `lieEval`, `lieDim` and `restrictInputs` are copied into the challenge) | `FiniteInputs.exists_finset_isOpen_dense_ae`, `Family.exists_finset_isOpen_dense_ae`, `Graph.exists_finset_isOpen_dense_ae` |
| `Glue` | `prop:glue`: (a) a law of a block is a law of the composition; (b) the entries of `AᵀA − BBᵀ` are laws of a family that depends on `(A, B)` only through `AB`; (c) for a real-analytic front `h(α, x)` followed by a network with `1, σ, σ'` independent, `N(θ) = N^tr(θ) ⊓ later` at a generic parameter, for a tail on a DAG and for a fully connected tail, and every law of the composition has its gradient in `later` and is a law of the truncated network (`comp` is in `Defs/Compose.lean`; the parameters of (b), the composition, the truncated network, `later` and `Indep3` are copied into the challenge) | `Blocks.isLaw_comp`, `Blocks.isLaw_balance`, `Blocks.kernel_compFamily_generic`, `Blocks.kernel_compFamily_layered_generic`, `Blocks.IsLaw.of_compFamily` |
| `MainClassification` | `prop:classH`, `thm:H`, `thm:analytic` in the paper's form, fully connected networks: (H) and (H₀) for nonconstant real-analytic `σ`; the neuron laws with (H) and biases, resp. (H₀) without biases, independent where one real-analytic `g ≢ 0` does not vanish; `σ` analytic, not affine, `h ≥ 2`, positive widths, with biases: with (H) the neuron laws are independent and complete near every `θ₀` with `g(θ₀) ≠ 0` (`CompleteNear`, in `Defs/MainText.lean`), without (H) every law on a preconnected set is constant | `MainText.FC.propertyH_iff`, `MainText.FC.propertyH₀_iff`, `MainText.FC.neuronLaws_withBiases`, `MainText.FC.neuronLaws_withoutBiases`, `MainText.FC.classification` |
| `MainNoBias` | `thm:monomial`, `eq:excess` in the paper's form: `σ` analytic, not affine, no biases, `h ≥ 2`, positive widths: a nonconstant law on a connected open set iff `σ = c z^r`, `c ≠ 0`, `r ≥ 2`; then completeness of the neuron laws near a generic parameter if `d_0, …, d_{h−2} ≥ 2`, and for `d_h = 1` exactly `S + Σ_{ℓ>ℓ₁} d_ℓ(d_{ℓ−1} − 1)` independent laws near a generic parameter | `MainText.FC.networks_without_biases`, `MainText.FC.exists_nonconstant_law_iff`, `MainText.FC.monomial_complete`, `MainText.FC.monomial_count` |
| `MainRecurrent` | `thm:recurrent` in the paper's form: `σ` analytic, not affine, positive widths; with (H) (without biases (H₀)) the `Λ_k` are laws, independent and complete near a generic parameter (without biases completeness for `d_0 ≥ 2`); otherwise every law on a preconnected set is constant | `MainText.Rnn.recurrent_withBiases`, `MainText.Rnn.recurrent_withoutBiases` |
| `MainConv` | `thm:conv` (a), (b), (c) in the paper's form, convolutional networks without padding (`ConvBox` and `toReadArch` copied into the challenge, the pooled network and its channel laws in `Defs/ConvPool.lean`), last layer on all positions, after global average pooling (with the output formula), and after pooling with any factor `κ ≠ 0` (`IndepRatFun`, `IsRationalFun`, `IsPoly` are copied into the challenge); also `zero_mem'`, `finite_P`, `zero_mem_P` | `MainText.Cnn.conv_allPositions`, `MainText.Cnn.conv_avgPool`, `MainText.Cnn.conv_pool` |
| `MainGlueBlocks` | `prop:glue` (a), (b) in the paper's form: a law of a block of a composition of differentiable blocks is a law of the composition (`chain`, `block` in `Defs/Chain.lean`); for a family depending on `(A, B)` only through `AB`, and for `x ↦ Φ(ϑ, x, u(ϑ, x)AB)`, the entries of `AᵀA − BBᵀ` are laws | `MainText.Glue.isLaw_chain`, `MainText.Glue.isLaw_balance`, `MainText.Glue.isLaw_balance_mul` |
| `MainGlueTail` | `prop:glue` (c) in the paper's form: an analytic front not constant in the input, followed by a fully connected network with `1, σ, σ'` independent over the rational functions (`IndepRatFun` copied into the challenge): every law is locally constant in the coordinates other than the front parameters and the first linear layer, and is a law of the truncated network | `MainText.Glue.glue_tail` |
| `MainDrift` | `prop:drift` in the paper's form, fully connected networks: `eq:drift` for `C¹` `σ` and a loss `Σ_j ℓ(f_θ(x_j), y_j)` with `ℓ(·, y)` of class `C¹`; for softplus `|Δ| ≤ (log 2)/β` and `eq:softplus` | `MainText.DriftLaw.drift`, `MainText.DriftLaw.drift_softplus` |
| `AppKernel` | `thm:kernel` for fully connected networks: (i) `1, σ, σ'` independent over the rational functions (`IndepRatFun` copied into the challenge): `N(θ) = 0` at a generic parameter and no nonconstant law; (ii) `σ = c e^{γz}`: `N(θ) = span{ζ_v}` of dimension `S` with biases, `N(θ) = 0` and no nonconstant law without biases; the sentence after `app-thm:kernel`: for `c e^{γz}` on a DAG with biases the `Λ_v` are complete near every parameter; for non-integer powers the `Λ_v` are independent and complete on `U` (`powerU` copied into the challenge); for rational `σ` (`IsRationalFun` copied into the challenge), analytic and not a polynomial, no nonconstant law on layered networks | `Appendix.KernelFC.tangent_kernel`, `Appendix.KernelLaws.exp_laws`, `power_laws`, `rat_laws` |
| `AppWideOnePower` | `prop:wide`, `prop:onepower` (with `m ≥ 1`) and `eq:radical` in the paper's form | `Appendix.WideNet.wide_noLaw`, `Appendix.OnePowerNet.onePower_complete`, `Appendix.Radical.radical_noLaw` |
| `AppCount` | `app-thm:M` with the count of laws and the dimension `D − m`; `arch-prop:finite`; `dag-thm:skip` at a generic parameter, with completeness of the balances (`skipLayered` copied into the challenge) | `Appendix.KernelCount.complete_and_count`, `Appendix.FiniteInputs.finite_inputs`, `Appendix.SkipGeneric.skip_generic` |
| `AppDilation` | `an-dil` and `na-lem:sep` in the generality of the paper (`IsRationalFun` copied into the challenge) | `Appendix.DilGeneral.dilation`, `Appendix.DilSep.separation` |
| `AppFlow` | laws and gradient flows (`app-sec:setting`) and `app-s-lem:kernel` (b), for regular families and for networks (the loss, the flows, constancy along flows and `IsRegular` copied into the challenge) | `Appendix.FlowLaw.constAlongFlows_iff`, `isLaw_iff_constAlongFlows`, `eventually_eq_of_constAlongFlows`, `Graph.isLaw_iff_constAlongFlows`, `Graph.eventually_eq_of_constAlongFlows` |
| `AppWhyH` | `app-prop:whyH` on a DAG with biases (the vector `ξ_v` copied into the challenge, `paramOf` in `Defs/ParamOf.lean`) | `Appendix.WhyH.whyH` |
| `AppRemAffine` | `app-rem:affine` for `(d_0, m, n)` (`aff`, `lawPaper` copied into the challenge, with `balLaw` and `lawUV`) | `Appendix.RemAffine.propertyH_aff`, `Appendix.RemAffine.isLaw_lawPaper` |
| `AppModule` | `dag-prop:module` (a), second sentence, with the balances, and (b), for modules without biases (`tau`, `moduleT`, the generic factor copied into the challenge); `val(B) = 0` iff `B` is a path (`pathEdges` copied into the challenge) | `Appendix.ModBalances.module_laws_with_balances`, `Appendix.DagGeneric.module_laws_generic`, `Appendix.DagPath.val_eq_zero_iff` |
| `AppExampleOne` | `dag-ex:three` (1) for every `r ≥ 2` (the graph in `Defs/DagExOne.lean`, the parameter `θm` copied into the challenge) | `Appendix.DagExOneGeneral.lieRank_eq` |
| `AppExampleTwo` | `dag-ex:three` (2) for every `r ≥ 2` (the graph in `Defs/DagExTwo.lean`, `BalanceComplete` in `Defs/BalanceComplete.lean`, the parameter `θm` copied into the challenge) | `Appendix.DagExTwoGeneral.lieRank_eq` |
| `AppProse` | statements of the prose: the network of width `100` of the introduction; softplus with `β ≠ 0`; the off-diagonal laws of linear networks; the counts for `(2, 6, 7, 1)`; the counts `2m − 1`, `(m + 1) + (m − 1)`, `m + 1` for one hidden layer (the definitions they use copied into the challenge); also `isInput_vIn`, to whose proof the definition `xIn` refers | `Appendix.WideIntro.intro_example`, `Appendix.SoftplusSharp.IsLaw.eq_softplusβ`, `Appendix.LinearBalance.isLaw_balLaw`, `Appendix.CountWide.wide_count`, `Appendix.MonomialCount.count_one_m_one`, `count_two_one_m_one`, `count_two_m_one_one` |
| `AppShared` | `arch-lem:shared` for the abstract unit of `arch-sec:shared` (the unit and its conditions in `Defs/SharedUnit.lean`), the sentence after it (laws under (H)) and `eq:drift` for networks with such a unit (the defect, `unitFamily` and the loss copied into the challenge) | `Appendix.SharedUnit.UnitNet.inner_zeta_gradient_comp`, `Appendix.SharedUnit.isLaw_of_propertyH`, `Appendix.SharedUnit.hasDerivAt_Lambda_flow` |
| `AppModuleFamily` | `dag-prop:module` (b) with the family of laws of its proof: the balances of all hidden neurons and `val(B_i)` laws of each module, independent near a generic parameter (`tau`, `moduleT` copied into the challenge) | `Appendix.ModFamily.module_family_laws` |
| `AppFlowAC` | laws and absolutely continuous gradient flows (`app-sec:setting`, after `app-def:law`), for regular families and for networks, and the first paragraph of the introduction for positively homogeneous activations (the loss, the solutions, constancy along them, `IsRegular` and `IsPosHomogeneous` copied into the challenge) | `Appendix.FlowAC.isLaw_iff_constAlongACFlows`, `isLaw_iff_constAlongACFlows_graph`, `Lambda_const_of_posHomogeneous` |
| `Reweighting` | `thm:weights` | `Selection.weights_iff` |
| `Gap` | `thm:gap` | `Selection.attainable`, `Selection.exists_chart` |
| `Bracket` | `prop:bracket` | `Selection.bracket` |

The challenge files `AnalyticProved`, `AnalyticNonPoly`, `AnalyticDepthTwo`, `AnalyticMain`,
`Complete` and `KnownTwo` were generated for an earlier version of the paper, and the comments
copied into them cite that version's labels (`an-main`, `app-thm:exp`, `app-thm:known`); the table
above gives the current labels.

In `Reweighting`, `Gap` and `Bracket` the limit map of the gradient flow is a hypothesis of the
statement (`IsLimitMap` in `Defs/Selection.lean`), as in the library.

## Running

Since Lean 4.35 the comparator is part of Lake (`lake comparator`); it needs `bwrap`
(bubblewrap) for its sandbox. From `lean/`:

```sh
lake exe cache get
lake comparator --config ComparatorChallenges/MonomialCount.json
# all of them:
for j in ComparatorChallenges/*.json; do lake comparator --config "$j" || echo "FAILED $j"; done
```

A run ends with `Your solution is okay!` and exit code 0. With the stand-alone
[comparator](https://github.com/leanprover/comparator) (and `landrun`, `lean4export` on `PATH`)
the command is `lake env comparator ComparatorChallenges/MonomialCount.json`; this has not been
tried here.

`.lake/packages` must be a real directory, not a symbolic link (the sandbox refuses a link).

**Last run:** 2026-12-29 to 2026-12-30, Lean 4.37.0, `lake comparator` with its sandbox, on
Linux: all sixty-two configurations accepted in one pass over the whole directory.
