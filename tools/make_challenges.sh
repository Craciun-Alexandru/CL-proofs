#!/bin/bash
# Regenerates lean/ComparatorChallenges from the library sources. Run from lean/.
set -e
E="python3 ../tools/extract_challenge.py"
C=ComparatorChallenges
L=ConservationLaws
mkdir -p $C/Defs
V="Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported."

$E $C/Defs/Family.lean "Mathlib.Analysis.InnerProductSpace.PiL2;Mathlib.Analysis.Calculus.Gradient.Basic;Mathlib.Analysis.Calculus.ContDiff.Basic;Mathlib.Analysis.Calculus.VectorField" \
"Trusted definitions: a parametrized family of functions, its fields X^i_x(θ) = ∇_θ f^i_θ(x),
the kernel N(θ), conservation laws, the Lie algebra of the fields and the number K(θ).
Sources: ConservationLaws/Abstract.lean, ConservationLaws/LieRank.lean.
$V" $L/Abstract.lean:Family,field,fields,kernel,IsLaw $L/LieRank.lean:LieGen,lieEval,lieRank

$E $C/Defs/Network.lean "ComparatorChallenges.Defs.Family;Mathlib.Order.WellFounded" \
"Trusted definitions: networks on a finite directed acyclic graph, the forward pass, the
network as a family, and the fully connected architecture (d_0, …, d_h).
Sources: ConservationLaws/Network.lean, ConservationLaws/Layered.lean.
$V" $L/Network.lean:Graph,IsInput,IsHidden,IsOutput,WithBiases,WithoutBiases,Input,Output,Hidden,Edge,Bias,Index,Param,weight,bias,pre,act,admissible,family $L/Layered.lean:LayeredVertex,layered

$E $C/Defs/PropertyH.lean "Mathlib.Analysis.SpecialFunctions.Pow.Real;Mathlib.Analysis.SpecialFunctions.Exp;Mathlib.Analysis.Calculus.ContDiff.Defs;Mathlib.Analysis.Calculus.Deriv.Basic;Mathlib.Analysis.InnerProductSpace.Basic" \
"Trusted definitions: property (H), activations with finitely many kinks, powers about a point.
(Mathlib.Analysis.InnerProductSpace.Basic is imported only so that the instance of a normed
space on ℝ is found by the same path as in the library.)
Sources: ConservationLaws/PropertyH.lean, ConservationLaws/ClassH.lean.
$V" $L/PropertyH.lean:PropertyH,PropertyH₀ $L/ClassH.lean:IsActivation,PropertyHOff,powerAbout

$E $C/Defs/Balance.lean "ComparatorChallenges.Defs.Network;ComparatorChallenges.Defs.PropertyH" \
"Trusted definitions: the balance Λ_v of a hidden neuron and the vector ζ_v (its gradient;
ζ_v does not occur in the challenge statements, it is copied so that the auxiliary constants of
the two definitions get the same names as in the library).
Source: ConservationLaws/NeuronLawDAG.lean.
$V" $L/NeuronLawDAG.lean:zeta,Lambda

$E $C/Defs/Module.lean "ComparatorChallenges.Defs.Network;Mathlib.Logic.Relation" \
"Trusted definitions: private modules of a graph, their value, the number m(G).
Source: ConservationLaws/PrivateModule.lean.
$V" $L/PrivateModule.lean:PathThrough,IsPrivateModule,moduleEdges,val,IsModuleFamily,moduleNumber

$E $C/Defs/Selection.lean "Mathlib.Analysis.InnerProductSpace.PiL2;Mathlib.Analysis.Calculus.Gradient.Basic;Mathlib.Analysis.Calculus.ContDiff.Basic;Mathlib.Analysis.Calculus.VectorField;Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional" \
"Trusted definitions of Section sec:selection: the weighted loss, its gradient, the set ℳ of
interpolating parameters, laws for F, the limit map Π_λ (a HYPOTHESIS of the theorems: its
existence and regularity are quoted in the paper, not proved here), the fields X_k = ∇F_k and
the map P.
Sources: ConservationLaws/Selection/Defs.lean, ConservationLaws/Selection/Bracket.lean.
$V" $L/Selection/Defs.lean:loss,gradLoss,interp,IsLawFor,IsLimitMap $L/Selection/Bracket.lean:X,projT

$E $C/Defs/Conv.lean "ComparatorChallenges.Defs.Family" \
"Trusted definitions: convolutional networks with kernels and biases shared over the positions,
per-channel linear maps between the levels, the forward pass and the network as a family.
Source: ConservationLaws/Conv/Model.lean.
$V" $L/Conv/Model.lean:Arch,WIdx,BIdx,instFintypeBIdx,Index,Param,Input,Output,Hidden,kern,bias,layer,act,pre,admissible,family

json () { # file, solution module, theorem names...
  f=$1; sol=$2; shift 2
  names=$(printf '    "%s",\n' "$@" | sed '$ s/,$//')
  cat > $C/$f.json <<JSON
{
  "challenge_module": "ComparatorChallenges.$f",
  "solution_module": "$sol",
  "theorem_names": [
$names
  ],
  "definition_names": [],
  "permitted_axioms": [
    "propext",
    "Quot.sound",
    "Classical.choice"
  ],
  "enable_nanoda": false
}
JSON
}
AN="Mathlib.Analysis.Analytic.Basic"

$E $C/MonomialCount.lean "ComparatorChallenges.Defs.Network;$AN" \
"Challenge: Theorem thm:monomial, second statement (equation eq:excess), in rank form.
Solution: ConservationLaws.layered.monomial_count (ConservationLaws/BottleneckCount.lean).
The statement of monomial_count refers to the proof of q < h + 1 created with
monomial_count_of_le, which precedes it in the library, so monomial_count_of_le (the same count
with the lower bounds of part (A) as hypotheses) and the definition headArch are stated here
too." $L/BottleneckLayered.lean:headArch $L/BottleneckCount.lean:monomial_count_of_le,monomial_count
json MonomialCount ConservationLaws.BottleneckCount ConservationLaws.layered.monomial_count_of_le ConservationLaws.layered.monomial_count

$E $C/MonomialPartA.lean "ComparatorChallenges.Defs.Network;$AN" \
"Challenge: Theorem app-thm:monomial, part (A): K(θ) = D - S at a generic parameter.
Solution: ConservationLaws.layered.monomial_partA (ConservationLaws/MonomialCount.lean)." $L/MonomialCount.lean:monomial_partA
json MonomialPartA ConservationLaws.MonomialCount ConservationLaws.layered.monomial_partA

$E $C/MonomialSeveralOutputs.lean "ComparatorChallenges.Defs.Network;$AN" \
"Challenge: Theorem app-m-thm:ext (i) = first statement of Theorem thm:monomial.
Solution: ConservationLaws.layered.monomial_several_outputs_general
(ConservationLaws/BottleneckCount.lean)." $L/BottleneckCount.lean:monomial_several_outputs_general
json MonomialSeveralOutputs ConservationLaws.BottleneckCount ConservationLaws.layered.monomial_several_outputs_general

$E $C/MonomialBias.lean "ComparatorChallenges.Defs.Network;$AN" \
"Challenge: Theorem app-m-thm:ext (ii) (Theorem thm:complete for σ = c (z - z_0)^r, r ≥ 2).
Solution: ConservationLaws.layered.monomial_bias (ConservationLaws/BiasCount.lean)." $L/BiasCount.lean:monomial_bias
json MonomialBias ConservationLaws.BiasCount ConservationLaws.layered.monomial_bias

$E $C/ClassificationH.lean "ComparatorChallenges.Defs.PropertyH;$AN" \
"Challenge: Proposition prop:classH / app-prop:classH (classification of property (H)).
Solutions: ConservationLaws.propertyH_iff_powerAbout_or_exp, ConservationLaws.analytic_propertyH_iff
(ConservationLaws/ClassH.lean)." $L/ClassH.lean:propertyH_iff_powerAbout_or_exp,analytic_propertyH_iff
json ClassificationH ConservationLaws.ClassH ConservationLaws.propertyH_iff_powerAbout_or_exp ConservationLaws.analytic_propertyH_iff

$E $C/OneLawPerNeuron.lean "ComparatorChallenges.Defs.Balance" \
"Challenge: Proposition thm:H / Theorem app-thm:H (ii), (iii), Proposition dag-prop:H:
one conservation law per hidden neuron, and their independence.
Solutions: ConservationLaws.Graph.isLaw_Lambda, ConservationLaws.Graph.linearIndependent_gradient_Lambda
(ConservationLaws/NeuronLawDAG.lean)." $L/NeuronLawDAG.lean:isLaw_Lambda,linearIndependent_gradient_Lambda
json OneLawPerNeuron ConservationLaws.NeuronLawDAG ConservationLaws.Graph.isLaw_Lambda ConservationLaws.Graph.linearIndependent_gradient_Lambda

$E $C/ModuleBound.lean "ComparatorChallenges.Defs.Module" \
"Challenge: Section dag-sec:modules, K ≤ D - S - m(G) for monomials on a DAG.
Solution: ConservationLaws.Graph.lieRank_add_card_hidden_add_moduleNumber_le
(ConservationLaws/DagRank.lean)." $L/DagRank.lean:lieRank_add_card_hidden_add_moduleNumber_le
json ModuleBound ConservationLaws.DagRank ConservationLaws.Graph.lieRank_add_card_hidden_add_moduleNumber_le

$E $C/CompletenessFromKernel.lean "ComparatorChallenges.Defs.Family" \
"Challenge: Proposition prop:kernel = Theorem app-thm:M (completeness from the kernel).
Solution: ConservationLaws.Family.IsLaw.exists_eq_comp_of_kernel_eq_span
(ConservationLaws/Completeness.lean)." $L/Completeness.lean:IsLaw.exists_eq_comp_of_kernel_eq_span
json CompletenessFromKernel ConservationLaws.Completeness ConservationLaws.Family.IsLaw.exists_eq_comp_of_kernel_eq_span

$E $C/Reweighting.lean "ComparatorChallenges.Defs.Selection" \
"Challenge: Theorem thm:weights (reweighting), given limit maps (a hypothesis, IsLimitMap).
Solution: ConservationLaws.Selection.weights_iff (ConservationLaws/Selection/Weights.lean)." $L/Selection/Weights.lean:weights_iff
json Reweighting ConservationLaws.Selection.Weights ConservationLaws.Selection.weights_iff

$E $C/Gap.lean "ComparatorChallenges.Defs.Selection;Mathlib.Topology.OpenPartialHomeomorph.Defs" \
"Challenge: Theorem thm:gap (attainable limits; the chart), given a limit map (a hypothesis).
Solutions: ConservationLaws.Selection.attainable, ConservationLaws.Selection.exists_chart
(ConservationLaws/Selection/Gap.lean)." $L/Selection/Gap.lean:exists_chart,attainable
json Gap ConservationLaws.Selection.Gap ConservationLaws.Selection.attainable ConservationLaws.Selection.exists_chart

$E $C/Bracket.lean "ComparatorChallenges.Defs.Selection;Mathlib.Analysis.Asymptotics.Defs" \
"Challenge: Proposition prop:bracket, given limit maps of class C² (a hypothesis).
Solution: ConservationLaws.Selection.bracket (ConservationLaws/Selection/Bracket.lean)." $L/Selection/Bracket.lean:bracket
json Bracket ConservationLaws.Selection.Bracket ConservationLaws.Selection.bracket

$E $C/AnalyticProved.lean "ComparatorChallenges.Defs.Network;$AN;Mathlib.Analysis.SpecialFunctions.Sigmoid;Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp;Mathlib.Algebra.Polynomial.Eval.Defs;Mathlib.Analysis.Calculus.Deriv.Basic" \
"Challenge: Theorem thm:analytic / an-main, the part proved without hypothesis: full Lie rank at
some parameter of every architecture for tanh, the logistic sigmoid, sin, every rational
activation without real poles which is not a polynomial, and (with biases) every real-analytic
nonrational σ with P₂σ' + P₁σ + P₀ = 0, P₁ ≠ 0, -P₂/P₁ not affine; no C² law for tanh.
The theorem in full is the challenge \`AnalyticMain\`.
Solutions: ConservationLaws.AnalyticStatement.fullRank_tanh, fullRank_sigmoid, fullRank_sin,
noLaw_tanh, fullRank_rational, fullRank_of_relation (ConservationLaws/AnalyticProved.lean)." $L/AnalyticProved.lean:fullRank_tanh,fullRank_sigmoid,fullRank_sin,noLaw_tanh,fullRank_rational,fullRank_of_relation
json AnalyticProved ConservationLaws.AnalyticProved ConservationLaws.AnalyticStatement.fullRank_tanh ConservationLaws.AnalyticStatement.fullRank_sigmoid ConservationLaws.AnalyticStatement.fullRank_sin ConservationLaws.AnalyticStatement.noLaw_tanh ConservationLaws.AnalyticStatement.fullRank_rational ConservationLaws.AnalyticStatement.fullRank_of_relation

$E $C/AnalyticNonPoly.lean "ComparatorChallenges.Defs.Network;ComparatorChallenges.Defs.PropertyH;$AN;Mathlib.Algebra.Polynomial.Eval.Defs" \
"Challenge: Theorem thm:analytic / app-thm:analytic / an-main for real-analytic activations which
are NOT polynomial functions (IsPoly, copied below): full Lie rank at some parameter of every
architecture with h ≥ 2, with and without biases, and no nonconstant C¹ conservation law.
The hypotheses are those of the statements withBiases / withoutBiases of the library plus ¬ IsPoly σ.
Solutions: ConservationLaws.AnalyticStatement.withBiases_nonPoly, withoutBiases_nonPoly,
noLaw_withBiases_nonPoly, noLaw_withoutBiases_nonPoly (ConservationLaws/AnalyticNonPoly.lean)." $L/AnalyticCases.lean:IsPoly $L/AnalyticNonPoly.lean:withBiases_nonPoly,withoutBiases_nonPoly,noLaw_withBiases_nonPoly,noLaw_withoutBiases_nonPoly
json AnalyticNonPoly ConservationLaws.AnalyticNonPoly ConservationLaws.AnalyticStatement.withBiases_nonPoly ConservationLaws.AnalyticStatement.withoutBiases_nonPoly ConservationLaws.AnalyticStatement.noLaw_withBiases_nonPoly ConservationLaws.AnalyticStatement.noLaw_withoutBiases_nonPoly

$E $C/AnalyticDepthTwo.lean "ComparatorChallenges.Defs.Network;ComparatorChallenges.Defs.PropertyH;$AN" \
"Challenge: Theorem thm:analytic / app-thm:analytic / an-main for networks with ONE HIDDEN LAYER
(architectures (d_0, d_1, d_2)), for every real-analytic activation with exactly the hypotheses of
the statements withBiases / withoutBiases of the library: full Lie rank at some parameter, full
Lie rank on a dense open set of parameters, and no nonconstant C¹ conservation law on a connected
open set of parameters, with and without biases.
Solutions: ConservationLaws.AnalyticStatement.withBiases_two, withoutBiases_two,
generic_withBiases_two, generic_withoutBiases_two, noLaw_withBiases_two, noLaw_withoutBiases_two
(ConservationLaws/AnalyticDepthTwo.lean)." $L/AnalyticDepthTwo.lean:withBiases_two,withoutBiases_two,generic_withBiases_two,generic_withoutBiases_two,noLaw_withBiases_two,noLaw_withoutBiases_two
json AnalyticDepthTwo ConservationLaws.AnalyticDepthTwo ConservationLaws.AnalyticStatement.withBiases_two ConservationLaws.AnalyticStatement.withoutBiases_two ConservationLaws.AnalyticStatement.generic_withBiases_two ConservationLaws.AnalyticStatement.generic_withoutBiases_two ConservationLaws.AnalyticStatement.noLaw_withBiases_two ConservationLaws.AnalyticStatement.noLaw_withoutBiases_two

$E $C/AnalyticMain.lean "ComparatorChallenges.Defs.Network;ComparatorChallenges.Defs.PropertyH;$AN" \
"Challenge: Theorem thm:analytic / app-thm:analytic / an-main IN FULL: every real-analytic
activation, every architecture (d_0, …, d_h) with h ≥ 2. With biases: σ not constant and without
property (H). Without biases: σ not affine and without property (H₀). In each case: full Lie rank
at some parameter, full Lie rank on a dense open set of parameters, and no nonconstant C¹
conservation law on a connected open set of parameters.
Solutions: ConservationLaws.AnalyticStatement.withBiases_main, withoutBiases_main,
generic_withBiases_main, generic_withoutBiases_main, noLaw_withBiases_main,
noLaw_withoutBiases_main (ConservationLaws/AnalyticMain.lean)." $L/AnalyticMain.lean:withBiases_main,withoutBiases_main,generic_withBiases_main,generic_withoutBiases_main,noLaw_withBiases_main,noLaw_withoutBiases_main
json AnalyticMain ConservationLaws.AnalyticMain ConservationLaws.AnalyticStatement.withBiases_main ConservationLaws.AnalyticStatement.withoutBiases_main ConservationLaws.AnalyticStatement.generic_withBiases_main ConservationLaws.AnalyticStatement.generic_withoutBiases_main ConservationLaws.AnalyticStatement.noLaw_withBiases_main ConservationLaws.AnalyticStatement.noLaw_withoutBiases_main

$E $C/Complete.lean "ComparatorChallenges.Defs.Balance;$AN;Mathlib.Analysis.SpecialFunctions.Exp" \
"Challenge: Theorem thm:complete (non-affine real-analytic σ with property (H), with biases,
h ≥ 1): K(θ) + S = D off the zero set of a nonzero real-analytic function, and every C¹ law is
locally a function of the S balances; and Theorem app-thm:exp (b): σ = c e^{γ z} without biases
has no nonconstant C¹ conservation law on a connected open set.
Solutions: ConservationLaws.complete_main, complete_laws_main, expThm_b_noLaw
(ConservationLaws/CompleteMain.lean)." $L/CompleteMain.lean:complete_main,complete_laws_main,expThm_b_noLaw
json Complete ConservationLaws.CompleteMain ConservationLaws.complete_main ConservationLaws.complete_laws_main ConservationLaws.expThm_b_noLaw

$E $C/KnownTwo.lean "ComparatorChallenges.Defs.Network;$AN;Mathlib.Analysis.SpecialFunctions.Sigmoid;Mathlib.Analysis.SpecialFunctions.Log.Basic;Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp;Mathlib.Analysis.SpecialFunctions.Sqrt;Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral" \
"Challenge: Theorem app-thm:known (2) (= Corollary app-s-cor:list): for softplus, SiLU, Swish
(β ≠ 0), Mish and GELU (definitions copied below), in every architecture with h ≥ 2, with or
without biases, the tangent kernel N(θ) vanishes off the zero set of a nonzero real-analytic
function, and every conservation law on a connected set is constant (KnownTwo, copied below).
Solutions: ConservationLaws.DeepKernel.known_two_softplus, known_two_silu, known_two_swish,
known_two_mish, known_two_gelu_holds (ConservationLaws/DeepKernel/Known.lean)." $L/Dilation/KnownActivations.lean:swish,silu,softplus $L/Dilation/Mish.lean:mish $L/Dilation/Gelu.lean:normPDF,normCDF,gelu $L/DeepKernel/Known.lean:KnownTwo,known_two_softplus,known_two_swish,known_two_silu,known_two_mish,known_two_gelu_holds
json KnownTwo ConservationLaws.DeepKernel.Known ConservationLaws.DeepKernel.known_two_softplus ConservationLaws.DeepKernel.known_two_swish ConservationLaws.DeepKernel.known_two_silu ConservationLaws.DeepKernel.known_two_mish ConservationLaws.DeepKernel.known_two_gelu_holds

$E $C/MonomialCaseM.lean "ComparatorChallenges.Defs.Network;$AN" \
"Challenge: Theorems app-thm:monomial (A), (B), app-m-thm:ext (i) and thm:monomial (equation
eq:excess) in rank form, with the hypotheses of case (M) of Proposition app-m-prop:main: h ≥ 1,
d_0, …, d_{h-2} ≥ 2, the width d_{h-1} arbitrary.
Solutions: ConservationLaws.layered.monomial_partA_unified, monomial_several_outputs_unified
(ConservationLaws/Unified/MainM.lean), monomial_partB_unified, monomial_count_unified
(ConservationLaws/Unified/MainB.lean)." $L/Unified/MainM.lean:monomial_partA_unified,monomial_several_outputs_unified $L/Unified/MainB.lean:monomial_partB_unified,monomial_count_unified
json MonomialCaseM ConservationLaws.Unified.MainB ConservationLaws.layered.monomial_partA_unified ConservationLaws.layered.monomial_several_outputs_unified ConservationLaws.layered.monomial_partB_unified ConservationLaws.layered.monomial_count_unified

$E $C/CaseS.lean "ComparatorChallenges.Defs.Network;Mathlib.Algebra.Polynomial.Eval.Defs;Mathlib.Algebra.Polynomial.Degree.Defs" \
"Challenge: Proposition app-m-prop:main in case (S), as the lower bound K(θ) ≥ D - S' for the
polynomial network (1, d_1, …, d_{h-1}, 1) without biases (equation pt-top).
Solution: ConservationLaws.layered.exists_le_lieRank_add_of_poly
(ConservationLaws/Unified/BridgeS.lean)." $L/Unified/BridgeS.lean:layered.exists_le_lieRank_add_of_poly
json CaseS ConservationLaws.Unified.BridgeS ConservationLaws.layered.exists_le_lieRank_add_of_poly

$E $C/NoWidthOne.lean "ComparatorChallenges.Defs.Network;Mathlib.Algebra.Polynomial.Eval.Defs;Mathlib.Algebra.Polynomial.Degree.Defs" \
"Challenge: Theorem app-thm:analytic for polynomial activations without biases, the case without
an inner layer of width one (Appendix E, Section pt-sec): networks (1, d_1, …, d_{h-1}, 1),
h ≥ 2, d_1, …, d_{h-2} ≥ 2; every C¹ law on a connected open set is constant.
Solution: ConservationLaws.layered.noLaw_noWidthOne_main (ConservationLaws/Poly/NoWidthOneMain.lean)." $L/Poly/NoWidthOneMain.lean:noLaw_noWidthOne_main
json NoWidthOne ConservationLaws.Poly.NoWidthOneMain ConservationLaws.layered.noLaw_noWidthOne_main

$E $C/NoBiasPoly.lean "ComparatorChallenges.Defs.Network;Mathlib.Algebra.Polynomial.Eval.Defs;Mathlib.Algebra.Polynomial.Degree.Defs" \
"Challenge: Theorem app-thm:analytic for polynomial activations without biases (Appendix E,
Section pt-sec, proof by induction on the depth with the splitting at a layer of width one):
σ a polynomial of degree r ≥ 2 which is not a monomial, every layered architecture
(d_0, …, d_h) without biases with h ≥ 2: full Lie rank at some parameter, full Lie rank on a
dense open set, and every C¹ law on a connected open set is constant.
Solution: ConservationLaws.layered.exists_fullRank_withoutBiases_unified,
ConservationLaws.layered.generic_withoutBiases_unified,
ConservationLaws.layered.noLaw_withoutBiases_unified_main (ConservationLaws/Poly/NoBiasFinal.lean)." $L/Poly/NoBiasFinal.lean:exists_fullRank_withoutBiases_unified,generic_withoutBiases_unified,noLaw_withoutBiases_unified_main
json NoBiasPoly ConservationLaws.Poly.NoBiasFinal ConservationLaws.layered.exists_fullRank_withoutBiases_unified ConservationLaws.layered.generic_withoutBiases_unified ConservationLaws.layered.noLaw_withoutBiases_unified_main

$E $C/Skip.lean "ComparatorChallenges.Defs.Network" \
"Challenge: Theorem dag-thm:skip in rank form: layered networks (d_0, …, d_{h-1}, 1) without
biases, d_0, …, d_{h-2} ≥ 2, σ(z) = z^r, with an arbitrary set of skip connections.
Solution: ConservationLaws.skipLayered.skip (ConservationLaws/Skip/Main.lean)." --drop-open=Polynomial $L/SkipLayered.lean:skipLayered $L/Skip/Main.lean:skip
json Skip ConservationLaws.Skip.Main ConservationLaws.skipLayered.skip

$E $C/KernelAnalytic.lean "ComparatorChallenges.Defs.Network;$AN;Mathlib.Algebra.Polynomial.Eval.Defs;Mathlib.Analysis.Calculus.Deriv.Basic" \
"Challenge: Theorem app-thm:kernel (a) on every directed acyclic graph, with any set of biased
vertices: if 1, σ, σ' are linearly independent over the polynomials (Indep3, copied below), then
N(θ) = 0 for generic θ, and every conservation law on a connected set is constant.
Solutions: ConservationLaws.Graph.kernel_eq_bot_generic_of_indep3, Graph.IsLaw.eq_of_indep3
(ConservationLaws/Kernel/Analytic.lean)." $L/Dilation/Scales.lean:f3,Indep3 $L/Kernel/Analytic.lean:kernel_eq_bot_generic_of_indep3,IsLaw.eq_of_indep3
json KernelAnalytic ConservationLaws.Kernel.Analytic ConservationLaws.Graph.kernel_eq_bot_generic_of_indep3 ConservationLaws.Graph.IsLaw.eq_of_indep3

$E $C/KernelExp.lean "ComparatorChallenges.Defs.Balance;$AN;Mathlib.Analysis.SpecialFunctions.Exp" \
"Challenge: Theorem app-thm:kernel (b) on every directed acyclic graph, with any set of biased
vertices: for σ(z) = c e^{γ z}, N(θ) is spanned by the vectors ζ_v(θ) of the biased hidden
neurons for generic θ; with biases every law is locally a C¹ function of the S laws Λ_v.
Solutions: ConservationLaws.Graph.kernel_eq_biasedZetaSpan_generic_exp,
Graph.IsLaw.exists_eq_comp_Lambda_exp (ConservationLaws/Kernel/Exp.lean)." $L/Kernel/Exp.lean:biasedZetaSpan,kernel_eq_biasedZetaSpan_generic_exp,IsLaw.exists_eq_comp_Lambda_exp
json KernelExp ConservationLaws.Kernel.Exp ConservationLaws.Graph.kernel_eq_biasedZetaSpan_generic_exp ConservationLaws.Graph.IsLaw.exists_eq_comp_Lambda_exp

$E $C/KernelPower.lean "ComparatorChallenges.Defs.Balance;Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace" \
"Challenge: Theorem app-thm:kernel (c) on a directed acyclic graph with biases, or with z_0 = 0
and two antecedents for every hidden neuron: for σ = c_± |z - z_0|^r with r > 0 not an integer,
N(θ) = span{ζ_v(θ)} for almost every θ in the set U (powerU, copied below); the exceptional set
powerU \ powerGood is a Lebesgue null set.
Solution: ConservationLaws.Graph.ae_kernel_eq_span_zeta_power_of_case
(ConservationLaws/Kernel/PowerNull.lean)." $L/Kernel/PowerU.lean:powerU $L/Kernel/Power.lean:powerGood $L/Kernel/PowerNull.lean:ae_kernel_eq_span_zeta_power_of_case
json KernelPower ConservationLaws.Kernel.PowerNull ConservationLaws.Graph.ae_kernel_eq_span_zeta_power_of_case

$E $C/KernelRational.lean "ComparatorChallenges.Defs.Network;$AN;Mathlib.Algebra.Polynomial.Eval.Defs" \
"Challenge: Theorem app-thm:kernel (d): σ rational without real poles and not a polynomial
(IsRat, IsPoly, copied below); for every layered network (d_0, …, d_h), h ≥ 1, with or without
biases, N(θ) = 0 for generic θ. The statement is given twice: kernel_eq_bot_generic_rat_poles is
proved by the paper's proof by poles, kernel_eq_bot_generic_rat by another argument.
Solutions: ConservationLaws.layered.kernel_eq_bot_generic_rat_poles
(ConservationLaws/Kernel/PolesMain.lean), ConservationLaws.layered.kernel_eq_bot_generic_rat
(ConservationLaws/Kernel/Rational.lean)." $L/AnalyticCases.lean:IsPoly,IsRat $L/Kernel/Rational.lean:kernel_eq_bot_generic_rat $L/Kernel/PolesMain.lean:kernel_eq_bot_generic_rat_poles
json KernelRational ConservationLaws.Kernel.PolesMain ConservationLaws.layered.kernel_eq_bot_generic_rat ConservationLaws.layered.kernel_eq_bot_generic_rat_poles

$E $C/KernelList.lean "ComparatorChallenges.Defs.Network;$AN;Mathlib.Analysis.SpecialFunctions.Sigmoid;Mathlib.Analysis.SpecialFunctions.Log.Basic;Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp;Mathlib.Analysis.SpecialFunctions.Sqrt;Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral" \
"Challenge: Corollary app-s-cor:list on every directed acyclic graph, with any set of biased
vertices: for tanh, the sigmoid, sin, softplus, SiLU, Swish (β ≠ 0), Mish and GELU (definitions
copied below), N(θ) = 0 for generic θ and every conservation law on a connected set is constant.
Solutions: ConservationLaws.Graph.kernel_eq_bot_generic_tanh, …, IsLaw.eq_gelu
(ConservationLaws/Kernel/List.lean)." $L/Dilation/KnownActivations.lean:swish,silu,softplus $L/Dilation/Mish.lean:mish $L/Dilation/Gelu.lean:normPDF,normCDF,gelu $L/Kernel/List.lean:kernel_eq_bot_generic_tanh,kernel_eq_bot_generic_sigmoid,kernel_eq_bot_generic_sin,kernel_eq_bot_generic_softplus,kernel_eq_bot_generic_swish,kernel_eq_bot_generic_silu,kernel_eq_bot_generic_mish,kernel_eq_bot_generic_gelu,IsLaw.eq_tanh,IsLaw.eq_sigmoid,IsLaw.eq_sin,IsLaw.eq_softplus,IsLaw.eq_swish,IsLaw.eq_silu,IsLaw.eq_mish,IsLaw.eq_gelu
json KernelList ConservationLaws.Kernel.List ConservationLaws.Graph.kernel_eq_bot_generic_tanh ConservationLaws.Graph.kernel_eq_bot_generic_sigmoid ConservationLaws.Graph.kernel_eq_bot_generic_sin ConservationLaws.Graph.kernel_eq_bot_generic_softplus ConservationLaws.Graph.kernel_eq_bot_generic_swish ConservationLaws.Graph.kernel_eq_bot_generic_silu ConservationLaws.Graph.kernel_eq_bot_generic_mish ConservationLaws.Graph.kernel_eq_bot_generic_gelu ConservationLaws.Graph.IsLaw.eq_tanh ConservationLaws.Graph.IsLaw.eq_sigmoid ConservationLaws.Graph.IsLaw.eq_sin ConservationLaws.Graph.IsLaw.eq_softplus ConservationLaws.Graph.IsLaw.eq_swish ConservationLaws.Graph.IsLaw.eq_silu ConservationLaws.Graph.IsLaw.eq_mish ConservationLaws.Graph.IsLaw.eq_gelu

$E $C/PowerUNull.lean "ComparatorChallenges.Defs.Balance;Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace" \
"Challenge: Theorem app-thm:kernel (c), last clause: if c₊ c₋ ≠ 0, the complement of the set U
(powerU, copied below) is a Lebesgue null set; hence, under the hypotheses of app-thm:kernel (c),
N(θ) = span{ζ_v(θ)} for almost every θ of the whole parameter space.
Solutions: ConservationLaws.Graph.volume_compl_powerU,
ConservationLaws.Graph.ae_kernel_eq_span_zeta_power_of_ne_zero
(ConservationLaws/Kernel/PowerUNull.lean)." $L/Kernel/PowerU.lean:powerU $L/Kernel/PowerUNull.lean:volume_compl_powerU,ae_kernel_eq_span_zeta_power_of_ne_zero
json PowerUNull ConservationLaws.Kernel.PowerUNull ConservationLaws.Graph.volume_compl_powerU ConservationLaws.Graph.ae_kernel_eq_span_zeta_power_of_ne_zero

$E $C/MonomialCountPaper.lean "ComparatorChallenges.Defs.Network;$AN" \
"Challenge: Theorem app-thm:monomial (B) and Theorem thm:monomial (equation eq:excess) in rank
form, by the argument of the paper (lower bound by Lemma app-m-lem:factor, upper bound by the
form (A, φ ∇T) of the Lie algebra): σ = z^r, r ≥ 2, no biases, d_h = 1, d_q = 1, and
d_0, …, d_{q-2} ≥ 2.
Solutions: ConservationLaws.layered.monomial_partB_paper, monomial_partB_zero_paper,
monomial_count_paper (ConservationLaws/Unified/PartBUpper.lean).
The statement of monomial_partB_paper refers to the proof of q < h + 1 created with the upper
bound lieRank_add_card_hidden_head_le_of_form, which precedes it in the library, so this upper
bound (K(θ) + S_head ≤ D_head at every parameter) and the definition headArch are stated here
too." $L/BottleneckLayered.lean:headArch $L/Unified/PartBUpper.lean:lieRank_add_card_hidden_head_le_of_form,monomial_partB_paper,monomial_partB_zero_paper,monomial_count_paper
json MonomialCountPaper ConservationLaws.Unified.PartBUpper ConservationLaws.layered.lieRank_add_card_hidden_head_le_of_form ConservationLaws.layered.monomial_partB_paper ConservationLaws.layered.monomial_partB_zero_paper ConservationLaws.layered.monomial_count_paper

$E $C/NonPolyBiased.lean "ComparatorChallenges.Defs.Network;ComparatorChallenges.Defs.PropertyH;$AN;Mathlib.Algebra.Polynomial.Eval.Defs;Mathlib.Analysis.SpecialFunctions.Exp" \
"Challenge: Theorem app-thm:nonpoly with biases, by the argument of the paper: σ real analytic on
ℝ, not a polynomial (IsPoly, copied below), and without property (H), respectively not of the
form c e^{γ z}; every C¹ conservation law of a layered network with biases, h ≥ 2, on a
connected open set is constant.
Solutions: ConservationLaws.NonPoly.noLaw_withBiases_nonPoly_unified,
noLaw_withBiases_nonPoly_notExp (ConservationLaws/NonPoly/BiasedR.lean)." $L/AnalyticCases.lean:IsPoly $L/NonPoly/BiasedR.lean:noLaw_withBiases_nonPoly_unified,noLaw_withBiases_nonPoly_notExp
json NonPolyBiased ConservationLaws.NonPoly.BiasedR ConservationLaws.NonPoly.noLaw_withBiases_nonPoly_unified ConservationLaws.NonPoly.noLaw_withBiases_nonPoly_notExp

$E $C/NonPolyUnbiased.lean "ComparatorChallenges.Defs.Network;$AN;Mathlib.Algebra.Polynomial.Eval.Defs" \
"Challenge: Theorem app-thm:nonpoly without biases, by the argument of the paper: σ real analytic
on ℝ and not a polynomial (IsPoly, copied below); every C¹ conservation law of a layered network
without biases, h ≥ 2, on a connected open set is constant.
Solution: ConservationLaws.NonPoly.noLaw_withoutBiases_nonPoly_unified
(ConservationLaws/NonPoly/PairsAssembly.lean)." $L/AnalyticCases.lean:IsPoly $L/NonPoly/PairsAssembly.lean:noLaw_withoutBiases_nonPoly_unified
json NonPolyUnbiased ConservationLaws.NonPoly.PairsAssembly ConservationLaws.NonPoly.noLaw_withoutBiases_nonPoly_unified

$E $C/AnalyticUnified.lean "ComparatorChallenges.Defs.Network;ComparatorChallenges.Defs.PropertyH;$AN" \
"Challenge: Theorem app-thm:analytic in the form about C¹ laws, assembled from the proofs of the
paper in Appendices C and E: every real-analytic activation, every architecture (d_0, …, d_h)
with h ≥ 2. With biases: σ not constant and without property (H). Without biases: σ not affine
and without property (H₀). In each case: no nonconstant C¹ conservation law on a connected open
set, full Lie rank at some parameter, and full Lie rank on a dense open set of parameters. The
statements are those of the challenge AnalyticMain.
Solutions: ConservationLaws.AnalyticStatement.noLaw_withBiases_unified,
noLaw_withoutBiases_unified, withBiases_unified, generic_withBiases_unified,
withoutBiases_unified, generic_withoutBiases_unified
(ConservationLaws/Unified/Analytic.lean)." $L/Unified/Analytic.lean:noLaw_withBiases_unified,noLaw_withoutBiases_unified,withBiases_unified,generic_withBiases_unified,withoutBiases_unified,generic_withoutBiases_unified
json AnalyticUnified ConservationLaws.Unified.Analytic ConservationLaws.AnalyticStatement.noLaw_withBiases_unified ConservationLaws.AnalyticStatement.noLaw_withoutBiases_unified ConservationLaws.AnalyticStatement.withBiases_unified ConservationLaws.AnalyticStatement.generic_withBiases_unified ConservationLaws.AnalyticStatement.withoutBiases_unified ConservationLaws.AnalyticStatement.generic_withoutBiases_unified

$E $C/OneLayer.lean "ComparatorChallenges.Defs.Network;ComparatorChallenges.Defs.PropertyH;$AN;Mathlib.Algebra.Polynomial.Eval.Defs;Mathlib.Analysis.Calculus.Deriv.Basic" \
"Challenge: Proposition prop:onelayer: the network (d, m, 1) with biases, σ real analytic and not
rational (Indep2, copied below) with R σ' = σ - Q for rational R ≠ 0 and Q, in the polynomial
form P₂ σ' + P₁ σ + P₀ = 0, P₁, P₂ ≠ 0 (RelData, copied below; R = -P₂/P₁, Q = -P₀/P₁). If a C¹
conservation law on a connected open set is not constant, then R(z) = p z + q is affine,
Q = 0, and σ has property (H) with r = 1; in the contrapositive form, if R is not affine or
Q ≠ 0, every C¹ law on a connected open set is constant.
Solutions: ConservationLaws.OneLayer.onelayer_dm, onelayer_noLaw
(ConservationLaws/OneLayer/Main.lean)." $L/Dilation/GenericScale.lean:f2,Indep2 $L/NonPoly/LawSplit.lean:RelData $L/OneLayer/Main.lean:onelayer_dm,onelayer_noLaw
json OneLayer ConservationLaws.OneLayer.Main ConservationLaws.OneLayer.onelayer_dm ConservationLaws.OneLayer.onelayer_noLaw

$E $C/Wide.lean "ComparatorChallenges.Defs.Network" \
"Challenge: Proposition prop:wide: the network (1, m, 1) without biases with σ(z) = z² + z has
full Lie rank K(θ) = 2m at every parameter whose output weights vanish and whose input weights
are distinct and nonzero, hence full Lie rank at some parameter. The vertices vIn, vHid k, vOut
of the network are copied below.
Solutions: ConservationLaws.Wide.lieRank_eq_finrank, exists_lieRank_eq_finrank
(ConservationLaws/Wide/Network.lean)." $L/Wide/Network.lean:dims,vIn,vHid,vOut,lieRank_eq_finrank,exists_lieRank_eq_finrank
json Wide ConservationLaws.Wide.Network ConservationLaws.Wide.lieRank_eq_finrank ConservationLaws.Wide.exists_lieRank_eq_finrank

$E $C/OnePower.lean "ComparatorChallenges.Defs.Network;$AN" \
"Challenge: Proposition prop:onepower, by the argument of the proposition: σ(z) = z^r, r ≥ 2, one
hidden layer, no biases, d = (d_0, m, 1) with d_0 ≥ 2. There is a parameter with
K(θ) ≥ m d_0 = D - m, and K(θ) + m = D off the zero set of a real-analytic function which is not
identically zero.
Solutions: ConservationLaws.OnePowerProp.exists_le_lieRank, monomial_partA,
exists_mul_le_lieRank (ConservationLaws/OnePower/Main.lean)." $L/OnePower/Main.lean:exists_le_lieRank,monomial_partA,exists_mul_le_lieRank
json OnePower ConservationLaws.OnePower.Main ConservationLaws.OnePowerProp.exists_le_lieRank ConservationLaws.OnePowerProp.monomial_partA ConservationLaws.OnePowerProp.exists_mul_le_lieRank

$E $C/ConvChannelLaw.lean "ComparatorChallenges.Defs.Conv;ComparatorChallenges.Defs.PropertyH" \
"Challenge: Proposition prop:shared: in a convolutional network (Defs/Conv.lean) whose levels are
joined by per-channel linear maps, with σ with property (H) and biases, or with property (H₀)
without biases, every hidden channel carries the conservation law Λ_{m,c} (copied below, with
its gradient ζ_{m,c}); these laws are independent at the parameters where every hidden channel
has an incoming kernel entry with p K ≠ 0 (or p b + q ≠ 0), and then dim N(θ) is at least the
number of hidden channels; they are also independent where every hidden channel has an
outgoing kernel entry with r K ≠ 0.
Solutions: ConservationLaws.Conv.Arch.isLaw_Lambda, isLaw_Lambda_withBiases,
isLaw_Lambda_withoutBiases, linearIndependent_zeta, linearIndependent_zeta_of_out,
linearIndependent_gradient_Lambda, card_hidden_le_finrank_kernel
(ConservationLaws/Conv/ChannelLaw.lean)." $L/Conv/ChannelLaw.lean:wcoef,bcoef,zeta,Lambda,isLaw_Lambda,isLaw_Lambda_withBiases,isLaw_Lambda_withoutBiases,linearIndependent_zeta,linearIndependent_zeta_of_out,linearIndependent_gradient_Lambda,card_hidden_le_finrank_kernel
json ConvChannelLaw ConservationLaws.Conv.ChannelLaw ConservationLaws.Conv.Arch.isLaw_Lambda ConservationLaws.Conv.Arch.isLaw_Lambda_withBiases ConservationLaws.Conv.Arch.isLaw_Lambda_withoutBiases ConservationLaws.Conv.Arch.linearIndependent_zeta ConservationLaws.Conv.Arch.linearIndependent_zeta_of_out ConservationLaws.Conv.Arch.linearIndependent_gradient_Lambda ConservationLaws.Conv.Arch.card_hidden_le_finrank_kernel

$E $C/Defs/Recurrent.lean "ComparatorChallenges.Defs.Balance" \
"Trusted definitions: the network with one recurrent hidden layer. The feedforward part is a
network on a graph with parameter η = (U, b, V, c); the recurrent weights W are indexed by pairs
of hidden neurons. With h_0 = 0: u_t = W h_{t-1} + U x_t + b, h_t = σ(u_t), y_t = V h_t + c.
The time is shifted by one: hid σ θ xs t is h_t, out σ θ xs t is y_{t+1}, xs t is x_{t+1}; the
family has the inputs (t, xs) and the outputs y_{t+1}. Lambda is the function Λ_k.
Source: ConservationLaws/Recurrent/Basic.lean.
$V" $L/Recurrent/Basic.lean:WSpace,RParam,etaₗ,eta,hid,out,family,Lambda

$E $C/Recurrent.lean "ComparatorChallenges.Defs.Recurrent;$AN" \
"Challenge: Theorem thm:recurrent (one recurrent hidden layer; feedforward part (d_0, d_1, d_2)).
(1) With property (H), every Λ_k is a conservation law, for every time and every input sequence
(k biased, or q = 0), and the gradients of the Λ_k are independent where no column V[:,k]
vanishes. (2) σ real-analytic, not affine, without (H) (with biases), resp. without (H₀)
(without biases): every C¹ function on a connected open set which satisfies the law equations
for t = 1, 2 is constant. (3) Completeness: with biases and (H), resp. without biases for
σ = z^r, r ≥ 2, d_0 ≥ 2: off the zero set of a real-analytic function of η which is not
identically zero, the gradient of every C¹ function satisfying the law equations for t = 1, 2
near θ₀ lies in the span of the gradients of the Λ_k at θ₀.
Solutions: ConservationLaws.Recurrent.isLaw_Lambda, linearIndependent_gradient_Lambda
(ConservationLaws/Recurrent/Law.lean), noLaw_withBiases, noLaw_withoutBiases
(ConservationLaws/Recurrent/NoLawLayered.lean), complete_withBiases, complete_withoutBiases_pow
(ConservationLaws/Recurrent/CompleteLayered.lean)." $L/Recurrent/Law.lean:isLaw_Lambda,linearIndependent_gradient_Lambda $L/Recurrent/NoLawLayered.lean:noLaw_withBiases,noLaw_withoutBiases $L/Recurrent/CompleteLayered.lean:complete_withBiases,complete_withoutBiases_pow
json Recurrent ConservationLaws.Recurrent.CompleteLayered ConservationLaws.Recurrent.isLaw_Lambda ConservationLaws.Recurrent.linearIndependent_gradient_Lambda ConservationLaws.Recurrent.noLaw_withBiases ConservationLaws.Recurrent.noLaw_withoutBiases ConservationLaws.Recurrent.complete_withBiases ConservationLaws.Recurrent.complete_withoutBiases_pow

$E $C/FiniteInputs.lean "ComparatorChallenges.Defs.Network;$AN;Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace" \
"Challenge: Remark rem:finite: finitely many inputs give the generic Lie rank. For real-analytic
vector fields B k, k ∈ I (I arbitrary), with maximal rank K, there is a finite set s of indices
such that the subfamily (B k)_{k ∈ s} has rank K on an open dense set whose complement is a null
set for every additive Haar measure, and at these points the whole family has rank K. The same
for a family whose fields θ ↦ ∇_θ f^i_θ(x) are analytic, with the inputs restricted to a finite
set S (restrictInputs, copied below), and for every network on a graph with a real-analytic
activation, where K is the maximal (generic) value of K(θ). LieSpan, lieEval and lieDim (the Lie
algebra generated by a family of vector fields, its evaluation at a point and the dimension of
the evaluation) are copied below.
Solutions: ConservationLaws.FiniteInputs.exists_finset_isOpen_dense_ae,
Family.exists_finset_isOpen_dense_ae, Graph.exists_finset_isOpen_dense_ae
(ConservationLaws/Finite/Inputs.lean)." $L/Words.lean:LieSpan,lieEval,lieDim $L/Finite/Inputs.lean:restrictInputs,exists_finset_isOpen_dense_ae
json FiniteInputs ConservationLaws.Finite.Inputs ConservationLaws.FiniteInputs.exists_finset_isOpen_dense_ae ConservationLaws.Family.exists_finset_isOpen_dense_ae ConservationLaws.Graph.exists_finset_isOpen_dense_ae

$E $C/Drift.lean "ComparatorChallenges.Defs.Balance;Mathlib.Analysis.SpecialFunctions.BinaryEntropy;Mathlib.Analysis.SpecialFunctions.Sigmoid;Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral;Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic" \
"Challenge: Proposition prop:drift and Lemma arch-lem:shared on a directed acyclic graph. The
defect of σ for (p, q, r) is Δ(z) = (p z + q) σ'(z) - r σ(z) (defect). For a hidden neuron v,
the forward pass in which the activation σ(u_v) is replaced by σ(u_v) + ε wherever it is used
is preShift, and the total derivative of a function g of the outputs with respect to the
activation of v is ∂g/∂a_v = d/dε g(u_o(ε))_o at ε = 0 (gPartial; actPartial for one output).
(1) Lemma arch-lem:shared: for v biased or q = 0, at an admissible input and for g
differentiable at the output, ⟨ζ_v(θ), ∇_θ g(f_θ(x))⟩ = (∂g/∂a_v) Δ(u_v); σ is only asked to be
differentiable off the set K. (2) Equation eq:drift: along θ'(t) = -∇L(θ(t)), with
L = ∑_j ℓ_j(f_θ(x_j)) (loss), d/dt Λ_v(θ(t)) = -∑_j δ_v(x_j) Δ(u_v(x_j)) with δ_v = ∂ℓ_j/∂a_v,
and if |Δ| ≤ M, |Λ_v(θ(T)) - Λ_v(θ(0))| ≤ M ∫_0^T ∑_j |δ_v(x_j)| dt. (3) For (p, q, r) =
(1, 0, 1): the defect of softplus σ_β(z) = β⁻¹ log(1 + e^{βz}) (softplusβ) is -β⁻¹ H(s), s the
sigmoid of βz and H the binary entropy, and lies in [-(log 2)/β, 0); the defect of GELU is
z² φ(z) ∈ [0, √(2/π) e^{-1}], with equality at z = √2; the defect of SiLU is z² s (1 - s) ∈
[0, 11/25]; the defect of β⁻¹ σ(βz) is β⁻¹ Δ(βz) (for a general triple, with q replaced by βq).
The activations are copied below.
Solutions: ConservationLaws.Drift.inner_zeta_gradient_comp, inner_zeta_field_eq
(ConservationLaws/Drift/Shared.lean), hasDerivAt_Lambda_flow, abs_Lambda_flow_sub_le
(ConservationLaws/Drift/Flow.lean), defect_softplusβ, defect_softplusβ_eq_neg_binEntropy,
defect_softplusβ_mem, abs_defect_softplusβ_le, defect_softplusβ_zero
(ConservationLaws/Drift/Softplus.lean), defect_rescale, defect_rescale_one, defect_gelu,
defect_gelu_mem, defect_gelu_sqrt_two, defect_silu, defect_silu_mem
(ConservationLaws/Drift/Defects.lean)." $L/Dilation/KnownActivations.lean:swish,silu $L/Dilation/Gelu.lean:normPDF,normCDF,gelu $L/Drift/Shared.lean:defect,preShift,actPartial,gPartial,inner_zeta_field_eq,inner_zeta_gradient_comp $L/Drift/Flow.lean:loss,hasDerivAt_Lambda_flow,abs_Lambda_flow_sub_le $L/Drift/Softplus.lean:softplusβ,defect_softplusβ,defect_softplusβ_eq_neg_binEntropy,defect_softplusβ_mem,abs_defect_softplusβ_le,defect_softplusβ_zero $L/Drift/Defects.lean:defect_rescale,defect_rescale_one,defect_gelu,defect_gelu_mem,defect_gelu_sqrt_two,defect_silu,defect_silu_mem
json Drift ConservationLaws ConservationLaws.Drift.inner_zeta_gradient_comp ConservationLaws.Drift.inner_zeta_field_eq ConservationLaws.Drift.hasDerivAt_Lambda_flow ConservationLaws.Drift.abs_Lambda_flow_sub_le ConservationLaws.Drift.defect_softplusβ ConservationLaws.Drift.defect_softplusβ_eq_neg_binEntropy ConservationLaws.Drift.defect_softplusβ_mem ConservationLaws.Drift.abs_defect_softplusβ_le ConservationLaws.Drift.defect_softplusβ_zero ConservationLaws.Drift.defect_rescale ConservationLaws.Drift.defect_rescale_one ConservationLaws.Drift.defect_gelu ConservationLaws.Drift.defect_gelu_mem ConservationLaws.Drift.defect_gelu_sqrt_two ConservationLaws.Drift.defect_silu ConservationLaws.Drift.defect_silu_mem

$E $C/Defs/ConvLaw.lean "ComparatorChallenges.Defs.Conv" \
"Trusted definitions: the vector ζ_{m,c} and the law Λ_{m,c} of a hidden channel of a
convolutional network.
Source: ConservationLaws/Conv/ChannelLaw.lean.
$V" $L/Conv/ChannelLaw.lean:wcoef,bcoef,zeta,Lambda

$E $C/Defs/ConvBox.lean "ComparatorChallenges.Defs.ConvLaw" \
"Trusted definitions for Theorem thm:conv (b), (c): the family f'_{θ'} = f_{Φ(θ')} (comap),
reading architectures (the weight layer n reads the activations at the position φ_n(s, τ) of the
level n) and their convolutional architecture toArch, and the network with a last layer shared
by all positions: its parameters SParam, the parameter embF θs of the reading architecture with
the last kernel V at every offset, the family sfamily, and its channel vectors zetaS.
Sources: ConservationLaws/Abstract.lean, ConservationLaws/Conv/ReadArch.lean,
ConservationLaws/Conv/SharedHead.lean.
$V" $L/Abstract.lean:comap $L/Conv/ReadArch.lean:ReadArch,readMap,toArch $L/Conv/SharedHead.lean:SWIdx,SParam,lastN,embF,res,sfamily,zetaS

$E $C/ConvKernel.lean "ComparatorChallenges.Defs.ConvBox;$AN;Mathlib.Algebra.Polynomial.Eval.Defs;Mathlib.Analysis.Calculus.Deriv.Basic;Mathlib.Analysis.SpecialFunctions.Exp" \
"Challenge: Theorem thm:conv (b), (c): convolutional networks without padding (ConvBox, copied
below): k spatial dimensions, the input box {π : π_i < M_i}, strides ρ_n ≥ 1 and finite windows
J_n ∋ 0 of offsets in ℕ^k; the positions P n of the level n + 1 are those at which the window fits
into the level n, and the network is the reading architecture toReadArch with
φ_n(π, j) = ρ_n π + j (the last layer with separate weights for all positions is the case in
which J_L is the box of the level L). All channel numbers are positive and every window lies in
the box of its level. (b) If 1, σ, σ' are linearly independent over the polynomials (Indep3,
copied below) for analytic σ, or σ is rational without real poles and not a polynomial (IsRat,
IsPoly, copied below), with or without biases: N(θ) = 0 off the zero set of a real-analytic
function which is not identically zero, and every conservation law on a connected open set is
constant. (c) For σ(z) = c e^{γ z}, c, γ ≠ 0: with biases N(θ) is spanned by the vectors ζ_{m,c}
of the hidden channels at a generic parameter, its dimension is the number of hidden channels,
and every law is locally a C¹ function of the laws Λ_{m,c}; without biases N(θ) = 0 at a
generic parameter. The same statements of (b) and (c) about N(θ) hold for the network whose last
layer has weights shared by all positions (sfamily). The theorems zero_mem', finite_P and
zero_mem_P are stated here because the definitions toReadArch and the instance of a finite type
on P n refer to their proofs.
Solutions: ConservationLaws.Conv.ConvBox.kernel_eq_bot_generic_indep3,
kernel_eq_bot_generic_rat, IsLaw.eq_of_indep3_or_rat, kernel_eq_span_generic_exp,
kernel_eq_bot_generic_exp, IsLaw.exists_eq_comp_Lambda_exp,
kernel_eq_bot_generic_shared_indep3, kernel_eq_bot_generic_shared_rat,
kernel_eq_span_generic_shared_exp, kernel_eq_bot_generic_shared_exp
(ConservationLaws/Conv/Box.lean)." $L/Dilation/Scales.lean:f3,Indep3 $L/AnalyticCases.lean:IsPoly,IsRat "$L/Conv/Box.lean:ConvBox,ρ',J',zero_mem',P,finite_P,instance,zero_mem_P,toReadArch,kernel_eq_bot_generic_indep3,kernel_eq_bot_generic_rat,IsLaw.eq_of_indep3_or_rat,kernel_eq_span_generic_exp,kernel_eq_bot_generic_exp,IsLaw.exists_eq_comp_Lambda_exp,kernel_eq_bot_generic_shared_indep3,kernel_eq_bot_generic_shared_rat,kernel_eq_span_generic_shared_exp,kernel_eq_bot_generic_shared_exp"
json ConvKernel ConservationLaws.Conv.Box "ConservationLaws.Conv.ConvBox.zero_mem'" ConservationLaws.Conv.ConvBox.finite_P ConservationLaws.Conv.ConvBox.zero_mem_P ConservationLaws.Conv.ConvBox.kernel_eq_bot_generic_indep3 ConservationLaws.Conv.ConvBox.kernel_eq_bot_generic_rat ConservationLaws.Conv.ConvBox.IsLaw.eq_of_indep3_or_rat ConservationLaws.Conv.ConvBox.kernel_eq_span_generic_exp ConservationLaws.Conv.ConvBox.kernel_eq_bot_generic_exp ConservationLaws.Conv.ConvBox.IsLaw.exists_eq_comp_Lambda_exp ConservationLaws.Conv.ConvBox.kernel_eq_bot_generic_shared_indep3 ConservationLaws.Conv.ConvBox.kernel_eq_bot_generic_shared_rat ConservationLaws.Conv.ConvBox.kernel_eq_span_generic_shared_exp ConservationLaws.Conv.ConvBox.kernel_eq_bot_generic_shared_exp

$E $C/Defs/Compose.lean "ComparatorChallenges.Defs.Family;Mathlib.Analysis.InnerProductSpace.ProdL2" \
"Trusted definition for Proposition prop:glue (a): the composition of a block with the rest of
the network.
Source: ConservationLaws/Blocks/Compose.lean.
$V" $L/Blocks/Compose.lean:comp

$E $C/Glue.lean "ComparatorChallenges.Defs.Network;ComparatorChallenges.Defs.Compose;$AN;Mathlib.Data.Matrix.Mul;Mathlib.Algebra.Polynomial.Eval.Defs;Mathlib.Analysis.Calculus.Deriv.Basic" \
"Challenge: Proposition prop:glue: gluing architectures. (a) Let a block F with parameter θ₁
receive the input y(θ₂, x) and let the rest of the network compute Ψ(θ₂, x, F_{θ₁}(y(θ₂, x)))
(comp). If the block is differentiable in θ₁ at its admissible inputs and Ψ is
differentiable in the output of the block, every conservation law H of the block on U gives the
conservation law (θ₁, θ₂) ↦ H(θ₁) of the composition on U × E₂. (b) If a family with the
parameter (A, B, ϑ) (LinParam, matA, matB, rest) depends on the matrices A and B only through
A B, every entry of AᵀA - BBᵀ (balance) is a conservation law on the whole parameter space.
(c) Let σ be real analytic with 1, σ, σ' linearly independent over the polynomials (Indep3,
copied below), let the front h(α, x) be real analytic in (α, x), and let the tail be a network
on a directed acyclic graph G. The composition is x ↦ G_η(h(α, x)) with the parameter
θ = (α, η) (compFamily), the truncated network is x ↦ B h(α, x) + b, the pre-activations of
the vertices with an input antecedent (truncFamily, IsFirst, inPart), and later is the space of
the directions with zero weights out of non-inputs and zero biases off the first layer. If for
some α₀ every vertex of the first layer has an input antecedent a with h_a(α₀, ·) not constant
(and some h_a(α₀, ·) is not constant), then off the zero set of a real-analytic function which
is not identically zero, N(θ) = N^tr(θ) ⊓ later; for a fully connected tail with positive
widths, with or without biases, it is enough that h(α, ·) is not constant for some α. Every
conservation law H of the composition on an open set U has a gradient in later at every point
of U and is a conservation law of the truncated network on U. The theorems weight_add,
weight_smul, bias_add, bias_smul, weight_zero and bias_zero are stated here because the
definition of later refers to them.
Solutions: ConservationLaws.Blocks.isLaw_comp (ConservationLaws/Blocks/Compose.lean),
isLaw_balance (ConservationLaws/Blocks/Linear.lean), kernel_compFamily_generic,
kernel_compFamily_layered_generic, IsLaw.of_compFamily
(ConservationLaws/Blocks/Generic.lean)." $L/Network.lean:weight_add,weight_smul,bias_add,bias_smul,weight_zero,bias_zero $L/Dilation/Scales.lean:f3,Indep3 $L/Blocks/Compose.lean:isLaw_comp $L/Blocks/Linear.lean:LinParam,matA,matB,rest,balance,isLaw_balance $L/Blocks/Lift.lean:IsFirst,inPart $L/Blocks/Comp.lean:CParam,cAlphaₗ,cEtaₗ,cAlpha,cEta,compFamily,truncFamily,later $L/Blocks/Generic.lean:kernel_compFamily_generic,kernel_compFamily_layered_generic,IsLaw.of_compFamily
json Glue ConservationLaws.Blocks ConservationLaws.Graph.weight_add ConservationLaws.Graph.weight_smul ConservationLaws.Graph.bias_add ConservationLaws.Graph.bias_smul ConservationLaws.Graph.weight_zero ConservationLaws.Graph.bias_zero ConservationLaws.Blocks.isLaw_comp ConservationLaws.Blocks.isLaw_balance ConservationLaws.Blocks.kernel_compFamily_generic ConservationLaws.Blocks.kernel_compFamily_layered_generic ConservationLaws.Blocks.IsLaw.of_compFamily

$E $C/Defs/MainText.lean "ComparatorChallenges.Defs.Family" \
"Trusted definition for the statements of the main text: a collection of laws is complete near
θ₀ if every conservation law on an open set containing θ₀ is, near θ₀, a C¹ function of the
collection.
Source: ConservationLaws/MainText/Basic.lean.
$V" $L/MainText/Basic.lean:CompleteNear

$E $C/MainClassification.lean "ComparatorChallenges.Defs.Balance;ComparatorChallenges.Defs.MainText;$AN" \
"Challenge: Proposition prop:classH, Proposition thm:H and Theorem thm:analytic of the main text,
in the paper's form, for fully connected networks (d_0, …, d_h). prop:classH: a nonconstant
real-analytic σ has property (H) iff σ = c (z - z₀)^n, n ≥ 1, or σ = c e^{γ z}, c, γ ≠ 0, and
property (H₀) iff σ = c z^n, n ≥ 1. thm:H: with (H) and biases, resp. (H₀) without biases, the
S functions Λ_v are conservation laws on the whole parameter space and are independent off the
zero set of a real-analytic function which is not identically zero. thm:analytic: σ
real-analytic and not affine, h ≥ 2, positive widths, with biases: with (H) the Λ_v are laws,
independent and complete near θ₀ (CompleteNear) at every θ₀ off the zero set of one
real-analytic function which is not identically zero; without (H) every law on a preconnected
set is constant.
Solutions: ConservationLaws.MainText.FC.propertyH_iff, propertyH₀_iff
(ConservationLaws/MainText/Activations.lean), neuronLaws_withBiases, neuronLaws_withoutBiases
(ConservationLaws/MainText/NeuronLaws.lean), classification
(ConservationLaws/MainText/Classification.lean)." $L/MainText/Activations.lean:propertyH_iff,propertyH₀_iff $L/MainText/NeuronLaws.lean:neuronLaws_withBiases,neuronLaws_withoutBiases $L/MainText/Classification.lean:classification
json MainClassification ConservationLaws.MainText.NoBiasExists ConservationLaws.MainText.FC.propertyH_iff ConservationLaws.MainText.FC.propertyH₀_iff ConservationLaws.MainText.FC.neuronLaws_withBiases ConservationLaws.MainText.FC.neuronLaws_withoutBiases ConservationLaws.MainText.FC.classification

$E $C/MainNoBias.lean "ComparatorChallenges.Defs.Balance;ComparatorChallenges.Defs.MainText;$AN" \
"Challenge: Theorem thm:monomial of the main text (networks without biases), in the paper's
form: σ real-analytic and not affine, the fully connected network (d_0, …, d_h), h ≥ 2, positive
widths, without biases. A nonconstant law on a connected open set exists iff σ = c z^r, c ≠ 0,
r ≥ 2; then, if d_0, …, d_{h-2} ≥ 2, the neuron laws are independent and complete near every θ₀
off the zero set of a real-analytic function which is not identically zero; and for d_h = 1, with
ℓ₁ the first layer of width one, near such θ₀ there are exactly
N = S + ∑_{ℓ > ℓ₁} d_ℓ (d_{ℓ-1} - 1) independent laws.
Solutions: ConservationLaws.MainText.FC.networks_without_biases
(ConservationLaws/MainText/NoBias.lean) and its parts exists_nonconstant_law_iff,
monomial_complete, monomial_count (ConservationLaws/MainText/NoBiasExists.lean,
NoBiasComplete.lean, NoBiasCount.lean)." $L/MainText/NoBiasExists.lean:exists_nonconstant_law_iff $L/MainText/NoBiasComplete.lean:monomial_complete $L/MainText/NoBiasCount.lean:monomial_count $L/MainText/NoBias.lean:networks_without_biases
json MainNoBias ConservationLaws.MainText.NoBias ConservationLaws.MainText.FC.exists_nonconstant_law_iff ConservationLaws.MainText.FC.monomial_complete ConservationLaws.MainText.FC.monomial_count ConservationLaws.MainText.FC.networks_without_biases

$E $C/MainRecurrent.lean "ComparatorChallenges.Defs.Recurrent;ComparatorChallenges.Defs.MainText;$AN" \
"Challenge: Theorem thm:recurrent of the main text, in the paper's form: one recurrent hidden
layer (the model is in Defs/Recurrent.lean), feedforward part (d_0, d_1, d_2) with positive
widths, σ real-analytic and not affine. With biases: with (H) the Λ_k are conservation laws,
independent and complete near θ₀ (CompleteNear) at every θ₀ off the zero set of a real-analytic
function which is not identically zero; without (H) every law on a preconnected set is
constant. Without biases the same with (H₀), completeness for d_0 ≥ 2.
Solutions: ConservationLaws.MainText.Rnn.recurrent_withBiases, recurrent_withoutBiases
(ConservationLaws/MainText/Recurrent.lean)." $L/MainText/Recurrent.lean:recurrent_withBiases,recurrent_withoutBiases
json MainRecurrent ConservationLaws.MainText.Recurrent ConservationLaws.MainText.Rnn.recurrent_withBiases ConservationLaws.MainText.Rnn.recurrent_withoutBiases

$E $C/Defs/Chain.lean "ComparatorChallenges.Defs.Family" \
"Trusted definitions for Proposition prop:glue (a) of the main text: the composition of L blocks
F_k, each with its own parameter space E_k, the parameter of the composition in the orthogonal
sum of the E_k, and a block as a family of its own.
Source: ConservationLaws/MainText/GlueBlocks.lean.
$V" $L/MainText/GlueBlocks.lean:Sig,ChainParam,run,chain,block

$E $C/MainGlueBlocks.lean "ComparatorChallenges.Defs.Chain;Mathlib.Data.Matrix.Mul" \
"Challenge: Proposition prop:glue (a), (b) of the main text, in the paper's form. (a) For a
composition f = F_{L-1} ∘ ⋯ ∘ F_0 of differentiable blocks (chain, block, in Defs/Chain.lean),
every law H of a block F_ℓ on U gives the law θ ↦ H(θ_ℓ) of f on {θ : θ_ℓ ∈ U}. (b) If a family
depends on the matrices A and B only through A B (LinParam, matA, matB, rest, copied below), in
particular for x ↦ Φ(ϑ, x, u(ϑ, x) A B), every entry of AᵀA - BBᵀ (balance) is a law on the
whole parameter space.
Solutions: ConservationLaws.MainText.Glue.isLaw_chain, isLaw_balance, isLaw_balance_mul
(ConservationLaws/MainText/GlueBlocks.lean)." $L/Blocks/Linear.lean:LinParam,matA,matB,rest,balance $L/MainText/GlueBlocks.lean:isLaw_chain,isLaw_balance,isLaw_balance_mul
json MainGlueBlocks ConservationLaws.MainText.GlueBlocks ConservationLaws.MainText.Glue.isLaw_chain ConservationLaws.MainText.Glue.isLaw_balance ConservationLaws.MainText.Glue.isLaw_balance_mul

$E $C/MainGlueTail.lean "ComparatorChallenges.Defs.Network;$AN;Mathlib.Algebra.Polynomial.Eval.Defs;Mathlib.Analysis.Calculus.Deriv.Basic;Mathlib.Analysis.Convex.Basic" \
"Challenge: Proposition prop:glue (c) of the main text, in the paper's form, for a fully
connected last block. Let the front h(α, x) be real analytic in (α, x) and not constant in x for
some α, followed by the fully connected network (d_0, …, d_h) with positive widths, with or
without biases, with σ real analytic and 1, σ, σ' linearly independent over the rational
functions (IndepRatFun, copied below). Every law H of the composition (compFamily, copied below)
on U takes the same value at two parameters with the same α, the same weights out of the inputs
and the same biases of the first layer, if both lie in one convex subset of U, and so on a
neighbourhood of every point of U; and H is a law of the truncated network x ↦ B h(α, x) + b
(truncFamily, copied below) on U.
Solution: ConservationLaws.MainText.Glue.glue_tail (ConservationLaws/MainText/GlueTail.lean)." $L/MainText/RationalIndep.lean:IndepRatFun $L/Blocks/Lift.lean:IsFirst,inPart $L/Blocks/Comp.lean:CParam,cAlphaₗ,cEtaₗ,cAlpha,cEta,compFamily,truncFamily $L/MainText/GlueTail.lean:glue_tail
json MainGlueTail ConservationLaws.MainText.GlueTail ConservationLaws.MainText.Glue.glue_tail

$E $C/MainDrift.lean "ComparatorChallenges.Defs.Balance;Mathlib.Analysis.SpecialFunctions.BinaryEntropy;Mathlib.Analysis.SpecialFunctions.Sigmoid;Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral;Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic" \
"Challenge: Proposition prop:drift of the main text, in the paper's form, for a hidden neuron v
of the fully connected network (d_0, …, d_h), with q = 0 if there are no biases. The defect is
Δ(z) = (p z + q) σ'(z) - r σ(z) (defect), δ_v(x_j) the derivative of ℓ(f_θ(x_j), y_j) with
respect to the activation of v (gPartial, defined by the perturbed forward pass preShift), and
L(θ) = ∑_j ℓ(f_θ(x_j), y_j) (loss), all copied below. For σ of class C¹ and ℓ(·, y) of class
C¹, along θ'(t) = -∇L(θ(t)): d/dt Λ_v(θ(t)) = -∑_j δ_v(x_j) Δ(u_v(x_j)). For softplus
σ(z) = β⁻¹ log(1 + e^{βz}) (softplusβ, copied below), β > 0, and (p, q, r) = (1, 0, 1):
|Δ| ≤ (log 2)/β and |Λ_v(θ(T)) - Λ_v(θ(0))| ≤ (log 2)/β ∫_0^T ∑_j |δ_v(x_j)| dt.
Solutions: ConservationLaws.MainText.DriftLaw.drift, drift_softplus
(ConservationLaws/MainText/Drift.lean)." $L/Drift/Shared.lean:defect,preShift,actPartial,gPartial $L/Drift/Flow.lean:loss $L/Drift/Softplus.lean:softplusβ $L/MainText/Drift.lean:drift,drift_softplus
json MainDrift ConservationLaws.MainText.Drift ConservationLaws.MainText.DriftLaw.drift ConservationLaws.MainText.DriftLaw.drift_softplus

$E $C/Defs/ConvPool.lean "ComparatorChallenges.Defs.ConvBox" \
"Trusted definitions for Theorem thm:conv of the main text, last layer after pooling: the channel
law LambdaP of a hidden channel of the network with a shared last layer (sidx places a
coordinate of this network among the coordinates of the position-wise network), the map D_κ
which multiplies the weights V of the last layer by κ (scale, with the factors sc), and the
network poolFamily whose last layer follows pooling with the factor κ.
Source: ConservationLaws/MainText/ConvPool.lean.
$V" $L/MainText/ConvPool.lean:sidx,LambdaP,sc,scale,poolFamily

$E $C/MainConv.lean "ComparatorChallenges.Defs.ConvBox;ComparatorChallenges.Defs.ConvPool;ComparatorChallenges.Defs.MainText;ComparatorChallenges.Defs.PropertyH;$AN;Mathlib.Algebra.Polynomial.Eval.Defs;Mathlib.Analysis.Calculus.Deriv.Basic;Mathlib.Analysis.SpecialFunctions.Exp" \
"Challenge: Theorem thm:conv of the main text, in the paper's form: convolutional networks
without padding (ConvBox, copied below; the reading architecture toReadArch and its
convolutional architecture are in Defs/ConvBox.lean), σ real-analytic and not affine, positive
channel numbers, windows inside the boxes of their levels. For the last layer on all positions
(conv_allPositions; the last weight layer has the window J_L, the box of the level L for a
linear layer with separate weights for all positions), after pooling with a factor κ ≠ 0
(conv_pool) and after global average pooling, κ = 1/N (conv_avgPool, with the last window the
box of the level L and the formula of the output): (a) with (H), resp. (H₀) without biases, the
channel laws (Arch.Lambda, resp. LambdaP) are laws on the whole parameter space and independent
off the zero set of a real-analytic function which is not identically zero; (b) if 1, σ, σ' are
linearly independent over the rational functions (IndepRatFun, copied below), or σ is rational
(IsRationalFun, copied below) and not a polynomial (IsPoly, copied below), every law on a
preconnected set is constant, with and without biases; (c) for σ = c e^{γ z}, c, γ ≠ 0, with
biases the channel laws of every triple of (H) are complete near every θ₀ off the zero set of a
real-analytic function which is not identically zero (CompleteNear), and without biases every
law on a preconnected set is constant. The theorems zero_mem', finite_P and zero_mem_P are
stated here because the definitions toReadArch and the instance of a finite type on P n refer to
their proofs.
Solutions: ConservationLaws.MainText.Cnn.conv_allPositions, conv_pool, conv_avgPool
(ConservationLaws/MainText/Conv.lean)." $L/AnalyticCases.lean:IsPoly $L/MainText/RationalIndep.lean:IndepRatFun $L/MainText/RationalAct.lean:IsRationalFun "$L/Conv/Box.lean:ConvBox,ρ',J',zero_mem',P,finite_P,instance,zero_mem_P,toReadArch" $L/MainText/Conv.lean:conv_allPositions,conv_pool,conv_avgPool
json MainConv ConservationLaws.MainText.Conv "ConservationLaws.Conv.ConvBox.zero_mem'" ConservationLaws.Conv.ConvBox.finite_P ConservationLaws.Conv.ConvBox.zero_mem_P ConservationLaws.MainText.Cnn.conv_allPositions ConservationLaws.MainText.Cnn.conv_pool ConservationLaws.MainText.Cnn.conv_avgPool

# The numbered statements of the appendices and statements of the prose, in the paper's form
# (ConservationLaws/Appendix/).

$E $C/AppKernel.lean "ComparatorChallenges.Defs.Balance;ComparatorChallenges.Defs.MainText;$AN;Mathlib.Algebra.Polynomial.Eval.Defs;Mathlib.Analysis.Calculus.Deriv.Basic;Mathlib.Analysis.SpecialFunctions.Exp;Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace" \
"Challenge: Theorem thm:kernel (fully connected networks) and the sentence after Theorem
app-thm:kernel (laws). thm:kernel: σ real-analytic, the fully connected network (d_0, …, d_h);
(i) if 1, σ, σ' are linearly independent over the rational functions (IndepRatFun, copied
below), with and without biases, N(θ) = 0 off the zero set of a real-analytic function which is
not identically zero, and every law on a preconnected set is constant; (ii) for σ = c e^{γ z},
c, γ ≠ 0, generically N(θ) is spanned by the S vectors ζ_v for (0, 1, γ) and has dimension S
with biases, N(θ) = 0 without biases, and without biases every law on a preconnected set is
constant. Laws: for σ = c e^{γ z} on a DAG with biases the S laws Λ_v are laws on the whole
parameter space and complete near every parameter (CompleteNear), without biases every law on
a preconnected set is constant; for σ = c_± |z - z_0|^r, r > 0 not an integer, with biases or
with z_0 = 0 and two antecedents for every hidden neuron, the Λ_v for (1, -z_0, r) are laws on
the whole parameter space, independent at every point of the set U (powerU, copied below) and
complete near every point of U; for σ rational (IsRationalFun, copied below), analytic and not a
polynomial, every law of a layered network with h ≥ 1 and positive widths on a preconnected set
is constant.
Solutions: ConservationLaws.Appendix.KernelFC.tangent_kernel
(ConservationLaws/Appendix/KernelFC.lean), ConservationLaws.Appendix.KernelLaws.exp_laws,
power_laws, rat_laws (ConservationLaws/Appendix/KernelLaws.lean)." $L/MainText/RationalIndep.lean:IndepRatFun $L/MainText/RationalAct.lean:IsRationalFun $L/Kernel/PowerU.lean:powerU $L/Appendix/KernelFC.lean:tangent_kernel $L/Appendix/KernelLaws.lean:exp_laws,power_laws,rat_laws
json AppKernel ConservationLaws ConservationLaws.Appendix.KernelFC.tangent_kernel ConservationLaws.Appendix.KernelLaws.exp_laws ConservationLaws.Appendix.KernelLaws.power_laws ConservationLaws.Appendix.KernelLaws.rat_laws

$E $C/AppWideOnePower.lean "ComparatorChallenges.Defs.Balance;ComparatorChallenges.Defs.MainText;$AN;Mathlib.Analysis.SpecialFunctions.Sqrt" \
"Challenge: Proposition prop:wide, Proposition prop:onepower and equation eq:radical, in the
paper's form. prop:wide: for σ(z) = z² + z and the network (1, m, 1) without biases, every law
on a preconnected set is constant. prop:onepower: for σ(z) = z^r, r ≥ 2, and the network
(d_0, m, 1) without biases, d_0 ≥ 2, m ≥ 1, the balances Λ_v for (1, 0, r) are laws on the whole
parameter space, and off the zero set of a real-analytic function which is not identically zero
they are independent and complete (CompleteNear). eq:radical: for σ(z) = z/√(1 + z²) and the
network (1, 1, 1, 1) without biases, every law on a preconnected set is constant.
Solutions: ConservationLaws.Appendix.WideNet.wide_noLaw (ConservationLaws/Appendix/Wide.lean),
ConservationLaws.Appendix.OnePowerNet.onePower_complete (ConservationLaws/Appendix/OnePower.lean),
ConservationLaws.Appendix.Radical.radical_noLaw (ConservationLaws/Appendix/Radical.lean)." $L/Appendix/Wide.lean:wide_noLaw $L/Appendix/OnePower.lean:onePower_complete $L/Appendix/Radical.lean:radical_noLaw
json AppWideOnePower ConservationLaws ConservationLaws.Appendix.WideNet.wide_noLaw ConservationLaws.Appendix.OnePowerNet.onePower_complete ConservationLaws.Appendix.Radical.radical_noLaw

$E $C/AppCount.lean "ComparatorChallenges.Defs.Balance;ComparatorChallenges.Defs.MainText;$AN" \
"Challenge: Theorem app-thm:M with the count, Proposition arch-prop:finite, and Theorem
dag-thm:skip at a generic parameter. app-thm:M: laws H_1, …, H_m on an open set U with
independent gradients on U and N = span{∇H_j} on a set dense in U are complete near every point
of U (CompleteNear); laws on an open subset of U with gradients independent at one point number
at most m; on the dense set the fields span a space of dimension D - m, and K = D - m if the
fields are smooth and every input is admissible. arch-prop:finite: for a family analytic in θ
there is a finite set X_0 of inputs such that a C¹ function H on an open set U orthogonal to the
gradients at the inputs of X_0 is a law on U, orthogonal to the gradients at every input, and
constant on every connected component of U if K(θ_1) = D at some θ_1. dag-thm:skip: σ(z) = z^r,
r ≥ 2, the layered network (d_0, …, d_{h-1}, 1), h ≥ 2, positive widths, d_0, …, d_{h-2} ≥ 2,
without biases, with any set of skip connections (skipLayered, copied below): K = D - S off the
zero set of a real-analytic function which is not identically zero, and the balances are
complete near every parameter off the zero set of a second such function.
Solutions: ConservationLaws.Appendix.KernelCount.complete_and_count
(ConservationLaws/Appendix/KernelCount.lean), ConservationLaws.Appendix.FiniteInputs.finite_inputs
(ConservationLaws/Appendix/FiniteInputs.lean), ConservationLaws.Appendix.SkipGeneric.skip_generic
(ConservationLaws/Appendix/SkipGeneric.lean)." --drop-open=Polynomial $L/SkipLayered.lean:skipLayered $L/Appendix/KernelCount.lean:complete_and_count $L/Appendix/FiniteInputs.lean:finite_inputs $L/Appendix/SkipGeneric.lean:skip_generic
json AppCount ConservationLaws ConservationLaws.Appendix.KernelCount.complete_and_count ConservationLaws.Appendix.FiniteInputs.finite_inputs ConservationLaws.Appendix.SkipGeneric.skip_generic

$E $C/AppDilation.lean "$AN;Mathlib.Analysis.InnerProductSpace.Basic;Mathlib.RingTheory.Finiteness.Defs;Mathlib.Algebra.Polynomial.Eval.Defs;Mathlib.Analysis.Calculus.Deriv.Basic;Mathlib.Topology.DiscreteSubset;Mathlib.Analysis.Normed.Module.Basic" \
"Challenge: Lemma an-dil and Lemma na-lem:sep in the generality of the paper. an-dil: for
functions f_1, …, f_n analytic on a preconnected set J ∋ 0 without nontrivial polynomial
relation on J, an open preconnected subset B of a real normed space, g analytic and not
constant on B, a finite-dimensional space V of functions analytic on B, and an open preconnected
I ∋ 0 with s g(B) ⊆ J for s ∈ I: for all s ∈ I outside a discrete subset of I (codiscreteWithin
I), a relation Σ v_i f_i(s g) = 0 on B with v_i ∈ V forces v_i = 0 on B. na-lem:sep: for σ
analytic on ℝ and not rational (IsRationalFun, copied below), and B, g, V as before, for all
s ∈ ℝ outside a discrete set, a relation α σ(s g) + β σ'(s g) + η = 0 on B with α, β, η ∈ V
gives (a) α = β = η = 0 if 1, σ, σ' have no nontrivial polynomial relation; (b) α = 0 if σ' is
rational; (c) β = -α R(s g) and η = -α Q(s g) where these are defined, if R σ' = σ - Q with
R = R_1/R_2, R_1, R_2 ≠ 0, and Q = Q_1/Q_2, Q_2 ≠ 0. (Mathlib.Analysis.InnerProductSpace.Basic is
imported only so that the instance of a normed space on ℝ is found by the same path as in the
library.)
Solutions: ConservationLaws.Appendix.DilGeneral.dilation (ConservationLaws/Appendix/DilGeneral.lean),
ConservationLaws.Appendix.DilSep.separation (ConservationLaws/Appendix/DilSep.lean)." $L/MainText/RationalAct.lean:IsRationalFun $L/Appendix/DilGeneral.lean:dilation $L/Appendix/DilSep.lean:separation
json AppDilation ConservationLaws ConservationLaws.Appendix.DilGeneral.dilation ConservationLaws.Appendix.DilSep.separation

$E $C/AppFlow.lean "ComparatorChallenges.Defs.Network;ComparatorChallenges.Defs.PropertyH;Mathlib.Analysis.InnerProductSpace.Adjoint;Mathlib.Order.Interval.Set.OrdConnected" \
"Challenge: conservation laws and gradient flows (app-sec:setting, subsec:setting) and Lemma
app-s-lem:kernel (b). The loss of a finite data set is L(θ) = Σ_j ℓ(f_θ(x_j), y_j) (loss), a
flow is a curve in U along which all training inputs are admissible and θ' = -P(θ) ∇L(θ) holds
within an interval I (IsFlow), and H is constant along flows if H ∘ γ is constant on I for all
data sets, losses differentiable in the prediction, order-connected I and flows γ on I
(ConstAlongFlows); a family is regular (IsRegular, copied below) if the admissible parameters of
an input form an open set on which f_θ(x) is differentiable with continuous gradient. For a
regular family whose functions are differentiable at the admissible inputs and H ∈ C¹(U), U
open: H is constant along the flows of P iff Pᵀ ∇H ∈ N on U; H is a law iff it is constant along
the gradient flows (P = 1); if P is continuous with P(θ) bijective on U and N = 0 on a set dense
in U, H constant along the flows of P is locally constant. The same for networks on a graph with
σ continuous and C¹ off a finite kink set.
Solutions: ConservationLaws.Appendix.FlowLaw.constAlongFlows_iff, isLaw_iff_constAlongFlows,
eventually_eq_of_constAlongFlows, Graph.isLaw_iff_constAlongFlows,
Graph.eventually_eq_of_constAlongFlows (ConservationLaws/Appendix/FlowLaw.lean)." $L/Abstract.lean:IsRegular $L/Appendix/FlowLaw.lean:loss,IsFlow,ConstAlongFlows,constAlongFlows_iff,isLaw_iff_constAlongFlows,eventually_eq_of_constAlongFlows
json AppFlow ConservationLaws.Appendix.FlowLaw ConservationLaws.Appendix.FlowLaw.constAlongFlows_iff ConservationLaws.Appendix.FlowLaw.isLaw_iff_constAlongFlows ConservationLaws.Appendix.FlowLaw.eventually_eq_of_constAlongFlows ConservationLaws.Graph.isLaw_iff_constAlongFlows ConservationLaws.Graph.eventually_eq_of_constAlongFlows

$E $C/Defs/ParamOf.lean "ComparatorChallenges.Defs.Network" \
"Trusted definition: the parameter of a network with prescribed weights and biases.
Source: ConservationLaws/SubNetwork.lean.
$V" $L/SubNetwork.lean:paramOf

$E $C/AppWhyH.lean "ComparatorChallenges.Defs.Balance;ComparatorChallenges.Defs.ParamOf" \
"Challenge: Proposition app-prop:whyH. σ differentiable and not constant, a curve (α, β, λ, s)
through (1, 0, 1, 0) at τ = 0, differentiable there with derivative (p, q, -r, s_0),
(p, q) ≠ (0, 0), along which λ σ(α z + β) = σ(z) + s for τ near 0; on a DAG with biases:
(p z + q) σ' = r σ + s_0; the vector ξ_v (xi, copied below: ζ_v and the entry -s_0 w_{vt} in the
bias of every successor t; paramOf is in Defs/ParamOf.lean) lies in N(θ) for every hidden v and θ; it is a gradient field iff
s_0 = 0; and then r ≠ 0, σ has (H) for (p, q, r), and ξ_v = ζ_v = ∇Λ_v.
Solution: ConservationLaws.Appendix.WhyH.whyH (ConservationLaws/Appendix/WhyH.lean)." $L/Appendix/WhyH.lean:extra,xi,whyH
json AppWhyH ConservationLaws.Appendix.WhyH ConservationLaws.Appendix.WhyH.whyH

$E $C/AppRemAffine.lean "ComparatorChallenges.Defs.Balance" \
"Challenge: Remark app-rem:affine. σ(z) = z + c (aff, copied below) has (H) for (1, c, 1) and, for
c ≠ 0, not (H₀); for the network (d_0, m, n) without biases with positive widths and u, v ∈ ℝ^m
with Σ u_k = Σ v_k = 0, H_{u,v} = Σ_o ⟨u, a_o⟩⟨v, a_o⟩ - ⟨Wᵀu, Wᵀv⟩ (lawPaper, copied below) is a
law on the whole parameter space. The definitions balLaw and lawUV are copied because the
definition lawPaper refers to an auxiliary proof created with lawUV.
Solutions: ConservationLaws.Appendix.RemAffine.propertyH_aff, isLaw_lawPaper
(ConservationLaws/Appendix/RemAffine.lean)." $L/Appendix/LinearBalance.lean:balLaw $L/Appendix/RemAffine.lean:aff,lawUV,lawPaper,propertyH_aff,isLaw_lawPaper
json AppRemAffine ConservationLaws.Appendix.RemAffine ConservationLaws.Appendix.RemAffine.propertyH_aff ConservationLaws.Appendix.RemAffine.isLaw_lawPaper

$E $C/AppModule.lean "ComparatorChallenges.Defs.Balance;ComparatorChallenges.Defs.Module;$AN" \
"Challenge: Proposition dag-prop:module and the sentence on paths after Definition dag-def:module,
for σ(z) = z^r without biases at the neurons of the modules. (a) For a private module (B, u, t)
with the polynomial T of Lemma dag-lem:T (moduleT, tau, copied below) and
g = T ∏_{b ∈ B} Σ_a w_{ab}² (genericFactor, copied below), real-analytic and not identically
zero: near every θ₀ with g(θ₀) ≠ 0 there are |E(B)| - 1 smooth functions of the weights of E(B),
with gradients orthogonal to ∇T, which are laws, have independent gradients and include the Λ_b
for (1, 0, r), b ∈ B. (b) For private modules with pairwise disjoint edge sets, r ≠ 0:
K ≤ D - S - Σ val(B_i) at every parameter, and near every parameter off the zero set of a
real-analytic function which is not identically zero there are S + Σ val(B_i) smooth laws with
independent gradients. val(B) = 0 iff B is a path u → b_0 → ⋯ → b_L → t (pathEdges, copied
below).
Solutions: ConservationLaws.Appendix.ModBalances.module_laws_with_balances
(ConservationLaws/Appendix/ModBalances.lean), ConservationLaws.Appendix.DagGeneric.module_laws_generic
(ConservationLaws/Appendix/DagGenericCount.lean), ConservationLaws.Appendix.DagPath.val_eq_zero_iff
(ConservationLaws/Appendix/DagPath.lean)." $L/ModuleT.lean:tau,moduleT $L/Appendix/ModBalances.lean:genericFactor,module_laws_with_balances $L/Appendix/DagGenericCount.lean:module_laws_generic $L/Appendix/DagPath.lean:pathEdges,val_eq_zero_iff
json AppModule ConservationLaws ConservationLaws.Appendix.ModBalances.module_laws_with_balances ConservationLaws.Appendix.DagGeneric.module_laws_generic ConservationLaws.Appendix.DagPath.val_eq_zero_iff

$E $C/Defs/BalanceComplete.lean "ComparatorChallenges.Defs.Balance;$AN" \
"Trusted definition: near a generic parameter every conservation law is a C¹ function of the
balances.
Source: ConservationLaws/BalanceIff.lean.
$V" $L/BalanceIff.lean:BalanceComplete

$E $C/Defs/DagExOne.lean "ComparatorChallenges.Defs.Network" \
"Trusted definition: the graph of Example dag-ex:three (1).
Source: ConservationLaws/DagExamples.lean.
$V" $L/DagExamples.lean:exampleOneAdj,instance,exampleOne

$E $C/Defs/DagExTwo.lean "ComparatorChallenges.Defs.Network" \
"Trusted definition: the graph of Example dag-ex:three (2).
Source: ConservationLaws/DagExTwo.lean.
$V" $L/DagExTwo.lean:exTwoAdj,instance,exTwo

$E $C/AppExampleOne.lean "ComparatorChallenges.Defs.Balance;ComparatorChallenges.Defs.ParamOf;ComparatorChallenges.Defs.DagExOne;$AN" \
"Challenge: Example dag-ex:three (1) for every r ≥ 2: σ(z) = z^r, the graph exampleOne (in
Defs/DagExOne.lean) without biases. D = 11, S = 5, K ≤ 5 at every parameter, K = 5 at the
parameter θm (copied below) and off the zero set of a real-analytic function which is not
identically zero, and near such parameters 6 smooth laws with independent gradients.
Solution: ConservationLaws.Appendix.DagExOneGeneral.lieRank_eq
(ConservationLaws/Appendix/DagExOneGeneral.lean)." $L/Appendix/DagExOneGeneral.lean:wt,θm,lieRank_eq
json AppExampleOne ConservationLaws.Appendix.DagExOneGeneral ConservationLaws.Appendix.DagExOneGeneral.lieRank_eq

$E $C/AppExampleTwo.lean "ComparatorChallenges.Defs.Balance;ComparatorChallenges.Defs.ParamOf;ComparatorChallenges.Defs.DagExTwo;ComparatorChallenges.Defs.BalanceComplete;$AN" \
"Challenge: Example dag-ex:three (2) for every r ≥ 2: σ(z) = z^r, the graph exTwo (in
Defs/DagExTwo.lean) without biases. D = 12, S = 5, K ≤ 7 at every parameter, K = 7 at the
parameter θm (copied below) and off the zero set of a real-analytic function which is not
identically zero, and every law is locally a C¹ function of the balances near the generic
parameters without zero coordinate (BalanceComplete, in Defs/BalanceComplete.lean).
Solution: ConservationLaws.Appendix.DagExTwoGeneral.lieRank_eq
(ConservationLaws/Appendix/DagExTwoGeneral.lean)." $L/Appendix/DagExTwoGeneral.lean:wt,θm,lieRank_eq
json AppExampleTwo ConservationLaws.Appendix.DagExTwoGeneral ConservationLaws.Appendix.DagExTwoGeneral.lieRank_eq

$E $C/AppProse.lean "ComparatorChallenges.Defs.Balance;ComparatorChallenges.Defs.MainText;$AN;Mathlib.Analysis.SpecialFunctions.Log.Basic;Mathlib.Analysis.SpecialFunctions.Exp;Mathlib.RingTheory.MvPolynomial.Homogeneous" \
"Challenge: statements made in the prose. The network of width 100 of the introduction: for
σ(z) = z² + z and (1, 100, 1) without biases, D = 200, the output is A x² + B x (coefA, coefB,
copied below), dim N(θ) ≥ 198 at every parameter, and every law on a preconnected set is
constant. Softplus σ_β(z) = β⁻¹ log(1 + e^{βz}) (softplusβ, copied below), β ≠ 0, on every DAG:
every law on a preconnected set is constant. Linear networks: for (d_0, d_1, d_2) with positive
widths, biases and σ = id, M_{jl} = Σ_c w_{cj} w_{cl} + b_j b_l - Σ_v w_{jv} w_{lv} (balLaw,
copied below) is a law on the whole parameter space. (2, 6, 7, 1) with σ(z) = z³ (dW, copied
below): D = 61, S = 13, at every parameter the output is a homogeneous polynomial of degree 9,
the evaluation gradients span at most 10 dimensions and dim N(θ) ≥ 51; generically K = 48 and K
exceeds that span by at least 38. One hidden layer, σ = c z^r, c ≠ 0, r ≥ 2, m ≥ 1: (1, m, 1)
has exactly 2m - 1 laws, (2, 1, m, 1) exactly (m + 1) + (m - 1) and (2, m, 1, 1) exactly m + 1, in
the sense of HasExactlyLaws (copied below).
Solutions: ConservationLaws.Appendix.WideIntro.intro_example (ConservationLaws/Appendix/WideIntro.lean),
ConservationLaws.Appendix.SoftplusSharp.IsLaw.eq_softplusβ (ConservationLaws/Appendix/SoftplusSharp.lean),
ConservationLaws.Appendix.LinearBalance.isLaw_balLaw (ConservationLaws/Appendix/LinearBalance.lean),
ConservationLaws.Appendix.CountWide.wide_count (ConservationLaws/Appendix/CountWide.lean),
ConservationLaws.Appendix.MonomialCount.count_one_m_one, count_two_one_m_one, count_two_m_one_one
(ConservationLaws/Appendix/MonomialCountInstances.lean). The theorem isInput_vIn is stated here
because the definition xIn refers to its proof." $L/Wide/Network.lean:dims,net,vIn,vHid,vOut,isInput_vIn,xIn $L/Appendix/WideIntro.lean:coefA,coefB,intro_example $L/Drift/Softplus.lean:softplusβ $L/Appendix/SoftplusSharp.lean:IsLaw.eq_softplusβ $L/Appendix/LinearBalance.lean:balLaw,isLaw_balLaw $L/Appendix/CountWide.lean:dW,wide_count $L/Appendix/MonomialCountInstances.lean:HasExactlyLaws,count_one_m_one,count_two_one_m_one,count_two_m_one_one
json AppProse ConservationLaws ConservationLaws.Wide.isInput_vIn ConservationLaws.Appendix.WideIntro.intro_example ConservationLaws.Appendix.SoftplusSharp.IsLaw.eq_softplusβ ConservationLaws.Appendix.LinearBalance.isLaw_balLaw ConservationLaws.Appendix.CountWide.wide_count ConservationLaws.Appendix.MonomialCount.count_one_m_one ConservationLaws.Appendix.MonomialCount.count_two_one_m_one ConservationLaws.Appendix.MonomialCount.count_two_m_one_one

$E $C/Defs/SharedUnit.lean "Mathlib.Analysis.InnerProductSpace.PiL2;Mathlib.Analysis.Calculus.Gradient.Basic;Mathlib.Analysis.Calculus.FDeriv.Prod" \
"Trusted definitions: the abstract unit of arch-sec:shared (a network with one unit used at
finitely many places, with the activations of the unit as free variables), the conditions on the
unit, the forward pass perturbed at the places of the unit, and the total derivative with
respect to the activation at one place. Source: ConservationLaws/Appendix/SharedUnit.lean.
$V" $L/Appendix/SharedUnit.lean:UnitNet,IsUnit,iter,act,f,unitPartial

$E $C/AppShared.lean "ComparatorChallenges.Defs.Network;ComparatorChallenges.Defs.PropertyH;ComparatorChallenges.Defs.SharedUnit" \
"Challenge: Lemma arch-lem:shared for the abstract unit of arch-sec:shared, the laws under
property (H) (the sentence after the lemma) and the drift formula eq:drift for networks with such
a unit. The abstract unit (UnitNet; it and the other definitions of the unit are in
Defs/SharedUnit.lean) is used at the places 0, …, n - 1; pre θ α s is its pre-activation u(s)
and out θ α the outputs, both functions of the parameter θ and of the activations α of the unit
at its places, differentiable, and u(s) depends only on the activations at the earlier places.
The forward pass perturbed by δ has the activations α_s = σ(u(s)) + δ_s (iter, act), the
outputs are f_θ = out θ (act θ 0) (f), and the total derivative of g with respect to the
activation at the place s is the derivative at ε = 0 of g at the outputs of the pass perturbed
by ε at s (unitPartial). The conditions on the unit (IsUnit): along ζ_in at fixed activations
u(s) moves by p u(s) + q and the outputs do not move; moving θ along ζ_out and the activations
by r α changes nothing. For σ differentiable and g differentiable at f_θ:
⟨ζ_in(θ) + ζ_out(θ), ∇_θ g(f_θ)⟩ = Σ_s (∂g/∂α_s) Δ(u(s)), with the defect
Δ(z) = (p z + q) σ'(z) - r σ(z) (defect, copied below). A network with a unit is a family of unit
networks N x, one for each input x, with the same directions (unitFamily, copied below). If σ has
property (H) for (p, q, r) and Λ is C¹ with ∇Λ = ζ_in + ζ_out, Λ is a law on the whole parameter
space. For the loss L(θ) = Σ_j ℓ_j(f_θ(x_j)) (loss, copied below) and a curve with
θ'(t) = -∇L(θ(t)): d/dt Λ(θ(t)) = -Σ_j Σ_s (∂ℓ_j/∂α_s)(x_j) Δ(u_s(x_j)).
Solutions: ConservationLaws.Appendix.SharedUnit.UnitNet.inner_zeta_gradient_comp
(ConservationLaws/Appendix/SharedUnit.lean), ConservationLaws.Appendix.SharedUnit.isLaw_of_propertyH,
hasDerivAt_Lambda_flow (ConservationLaws/Appendix/SharedUnitLaw.lean)." $L/Drift/Shared.lean:defect $L/Appendix/SharedUnit.lean:inner_zeta_gradient_comp $L/Appendix/SharedUnitLaw.lean:unitFamily,isLaw_of_propertyH,loss,hasDerivAt_Lambda_flow
json AppShared ConservationLaws.Appendix.SharedUnitLaw ConservationLaws.Appendix.SharedUnit.UnitNet.inner_zeta_gradient_comp ConservationLaws.Appendix.SharedUnit.isLaw_of_propertyH ConservationLaws.Appendix.SharedUnit.hasDerivAt_Lambda_flow

$E $C/AppModuleFamily.lean "ComparatorChallenges.Defs.Balance;ComparatorChallenges.Defs.Module;$AN" \
"Challenge: Proposition dag-prop:module (b), with the family of laws of its proof. σ(z) = z^r,
r ≥ 1, private modules (B_i, u_i, t_i) whose neurons carry no bias, with pairwise disjoint edge
sets E(B_i), and the polynomials T_i of Lemma dag-lem:T (moduleT, tau, copied below). There is
a real-analytic function g on the parameter space, not identically zero, with g(θ) ≠ 0 exactly
when no coordinate of θ vanishes and T_i(θ) ≠ 0 for all i, such that near every θ₀ with
g(θ₀) ≠ 0, inside every neighbourhood of θ₀, there is an open neighbourhood U of θ₀ on which the
balances Λ_v for (1, 0, r) of all hidden neurons and, for each i, val(B_i) smooth functions
η_{i,k} of the weights of E(B_i) with ⟨∇η_{i,k}, ∇T_i⟩ = 0 on U are laws, with linearly
independent gradients at every point of U.
Solution: ConservationLaws.Appendix.ModFamily.module_family_laws
(ConservationLaws/Appendix/ModFamilyLaws.lean)." $L/ModuleT.lean:tau,moduleT $L/Appendix/ModFamilyLaws.lean:module_family_laws
json AppModuleFamily ConservationLaws.Appendix.ModFamilyLaws ConservationLaws.Appendix.ModFamily.module_family_laws

$E $C/AppFlowAC.lean "ComparatorChallenges.Defs.Balance;Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun" \
"Challenge: conservation laws along absolutely continuous trajectories (app-sec:setting, after
Definition app-def:law) and the first paragraph of the introduction. The loss of a finite data
set is L(θ) = Σ_j ℓ(f_θ(x_j), y_j) (loss); an absolutely continuous solution of the gradient
flow in U on [a, b] is a curve, absolutely continuous on [a, b] and with values in U there, such
that for almost every t ∈ [a, b] all training inputs are admissible at γ(t) and
γ'(t) = -∇L(γ(t)) (IsACFlow); H is constant along these solutions if H ∘ γ is constant on [a, b]
for all data sets, labels, losses differentiable in the prediction and solutions γ
(ConstAlongACFlows). For a regular family (IsRegular, copied below) whose functions are
differentiable at the admissible inputs, and for a network on a graph with σ continuous and C¹
off a finite kink set, U open and H ∈ C¹(U): H is a law on U iff it is constant along these
solutions. For σ positively homogeneous of degree r (IsPosHomogeneous, copied below), kink set
{0}, and a hidden neuron v: Λ_v for (1, 0, r) is constant along these solutions in the whole
parameter space.
Solutions: ConservationLaws.Appendix.FlowAC.isLaw_iff_constAlongACFlows,
isLaw_iff_constAlongACFlows_graph, Lambda_const_of_posHomogeneous
(ConservationLaws/Appendix/FlowAC.lean)." $L/Abstract.lean:IsRegular $L/ForMathlib/PosHomogeneous.lean:IsPosHomogeneous $L/Appendix/FlowLaw.lean:loss $L/Appendix/FlowAC.lean:IsACFlow,ConstAlongACFlows,isLaw_iff_constAlongACFlows,isLaw_iff_constAlongACFlows_graph,Lambda_const_of_posHomogeneous
json AppFlowAC ConservationLaws.Appendix.FlowAC ConservationLaws.Appendix.FlowAC.isLaw_iff_constAlongACFlows ConservationLaws.Appendix.FlowAC.isLaw_iff_constAlongACFlows_graph ConservationLaws.Appendix.FlowAC.Lambda_const_of_posHomogeneous
