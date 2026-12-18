-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticSector
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticPowerCounting
import TiltedIsing.Impl.RG.JetKernelOneStepCoordinates
import Mathlib.Tactic

/-! # Summing the quadratic displacement bound over field labels -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. At a fixed selection and either outgoing
colour order, sum the signed quadratic displacement defect over
all field labels and positions. Only the marked input supplies a
first moment. Grouping the labels into their complete words incurs
no factor counting label configurations. The constants precede the
sampled member, torus, character, insertion and its support. -/
theorem witnessEndpoint_sampledQuadraticSector_labelSum_le_of_shellBudget
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants)
    (H lo Imax cPlanar : ℝ) (hH : 0 < H) (hlo : 0 < lo)
    (hI : 1 ≤ Imax) (hInv : ‖jetAdaptedMomentumInverse D‖ ≤ Imax)
    (hcost : C.cΓ = lastMode_physicalShellGramCost H Imax lo C.c₁ cPlanar)
    (U : ℝ) (hU : 0 ≤ U) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
    ∀ {κ₀ ρ₀ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀),
      O.FlowIsCausal →
      LastModeSampledF54ShellBudget D O.normalizedShells
        (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
        H lo C →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ J : ℕ, lo ≤ (T.scale : ℝ) * infraredScale D.shell J →
      ∀ j ≤ J,
      let RN := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
      (∀ k ≤ j, |RN.z k| ≤ ε) →
      let Γ := torusFirstStepModePeriodLattice T
      let s := infraredScale D.shell j
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      ∀ {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 2)),
        (∀ i, Even (a.words i).length) →
      ∀ (root : Fin (r + 1))
        (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (anchor : Q[Γ]) (order : Equiv.Perm (Fin 2)),
      let f i := (a.words i).length
      let b (i : Fin q) := Fin.castAdd 2 (Fin.castAdd q i)
      let w (i : Fin q) := Fin.castAdd 2 (Fin.natAdd q i)
      let e (i : Fin 2) := Fin.natAdd (q + q) (order i)
      ∀ (p₀ p₁ : FiniteVolumeBBFGrid Γ),
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₀) ≤ U * s →
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₁) ≤ U * s →
      let Row i := Fin (f i) → Unit × Q[Γ]
      let Word i := Fin (f i) → JetLeg
      ∀ (coef : (i : Fin (r + 1)) → Word i → Row i → ℂ),
      (∀ i, i ≠ root → ∀ L y (x : Q[Γ]),
        ‖coef i L (fun j => ((y j).1, (y j).2 + x))‖ = ‖coef i L y‖) →
      ∀ (lift : Word root → Row root → Fin (f root) → ℤ × ℤ)
        (d : Word root → Row root → ℝ),
      (∀ L y, 0 ≤ d L y) →
      (∀ L y k, ((lift L y k : ℤ × ℤ) : Q[Γ]) = (y k).2 - anchor) →
      (∀ L y k, momentumNorm (rgIntegerDisplacement (lift L y k)) ≤ d L y) →
      let G (L : Word root) (y : Row root) :=
        s * d L y * Real.exp ((C.κ / 16) * Real.sqrt (s * d L y))
      let Mass (i : Fin (r + 1)) (L : Word i) :=
        (s ^ 2)⁻¹ * (C.ρ * Real.sqrt s) ^ f i * s ^ (∑ k, (L k).2.order) *
          ∑ y : {y : Row i // i ≠ root → (y (pivot i)).2 = 0},
            ‖coef i L y.val‖ * (if h : i = root then
              G (fun k => L (Fin.cast (congrArg f h.symm) k))
                (fun k => y.val (Fin.cast (congrArg f h.symm) k)) else 1)
      let word (label : Fin (q + q + 2) → JetLeg) (i : Fin (r + 1)) : Word i :=
        fun k => label ((a.words i).get k)
      let Good (label : Fin (q + q + 2) → JetLeg) :=
        (∀ i, (label (b i)).1.val % 2 = 0) ∧ (∀ i, (label (w i)).1.val % 2 = 1)
      let pair (l m : JetLeg × Q[Γ]) := finiteVolumeBBFGridPairing Γ τ (O.normalizedShells j)
        (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)
      let idx (y : (i : Fin (r + 1)) → Row i) (k : Fin (q + q + 2)) :=
        (y (a.owner k) (a.wordSlot k)).2
      let base (y : (i : Fin (r + 1)) → Row i) (k : Fin (q + q + 2)) :=
        if a.owner k = root then anchor else idx y k
      let shift label (y : (i : Fin (r + 1)) → Row i) (k : Fin (q + q + 2)) :=
        if h : a.owner k = root then lift (word label root) (y root) (Fin.cast (congrArg f h) (a.wordSlot k))
        else 0
      let loc (label : Fin (q + q + 2) → JetLeg) (z : Fin (q + q + 2) → Q[Γ]) (k : Fin (q + q + 2)) :=
        finiteVolumeBBFSiteLeg Γ (label k, z k)
      let A label (z : Fin (q + q + 2) → Q[Γ]) :=
        finiteVolumeBBFGridBlack Γ τ (loc label z (e 0)) p₀ *
          finiteVolumeBBFGridWhite Γ τ (loc label z (e 1)) p₁
      let M label (z : Fin (q + q + 2) → Q[Γ]) : Matrix (Fin q) (Fin q) ℂ :=
        fun i k => pair (label (b i), z (b i)) (label (w k), z (w k))
      let gu label (y : (i : Fin (r + 1)) → Row i) (k : Fin (q + q + 2)) :=
        (τ (infraredLabelFlavor (label k).1) (shift label y k))⁻¹
      let gv label (y : (i : Fin (r + 1)) → Row i) (k : Fin (q + q + 2)) :=
        τ (infraredLabelFlavor (label k).1) (shift label y k)
      let phase label y := ((∏ i, gu label y (b i)) * ∏ i, gv label y (w i)) *
        (gu label y (e 0) * gv label y (e 1))
      let defect label y := A label (idx y) * renormalizedVertexCumulant a (M label (idx y)) -
        (phase label y)⁻¹ * (A label (base y) * renormalizedVertexCumulant a (M label (base y)))
      let trees := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {p : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex p = i})) : ℝ)
      let factor := (s / (Fintype.card Q[Γ] : ℝ)) * ((max 1 U) ^ 4 / C.ρ ^ 2) *
        (C.c₁ / C.cΓ) ^ r * (Real.sqrt C.cΓ / C.ρ) ^ (q + q) * trees * K * (f root : ℝ)
      (∑ label ∈ Finset.univ.filter Good,
        ∑ y, ‖(∏ i, coef i (word label i) (y i)) * defect label y‖) ≤
        factor * ∏ i, ∑ L, Mass i L := by
  obtain ⟨ε, K, hε, hK, bound⟩ :=
    witnessEndpoint_sampledQuadraticSector_sum_le_of_shellBudget D C H lo Imax cPlanar
      hH hlo hI hInv hcost U hU
  refine ⟨ε, K, hε, hK, ?_⟩
  intro κ₀ ρ₀ O hO hbgt T hT θ hθ J hstop j hj RN hz Γ s τ r q a ha root pivot anchor order
    f b w e p₀ p₁ hp₀ hp₁ Row Word coef hc lift d hd hproj hlift G Mass word Good pair idx base
    shift loc A M gu gv phase defect trees factor
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hΛ : 0 ≤ C.c₁ / C.cΓ := div_nonneg C.c₁_pos.le C.cΓ_pos.le
  have hmass (i : Fin (r + 1)) (L : Word i) : 0 ≤ Mass i L := by
    unfold Mass
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) ?_)
    split_ifs
    · exact mul_nonneg (mul_nonneg hs.le (hd _ _)) (Real.exp_pos _).le
    · exact zero_le_one
  have hpoint (label : Fin (q + q + 2) → JetLeg) (hl : Good label) :
      (∑ y, ‖(∏ i, coef i (word label i) (y i)) * defect label y‖) ≤
        factor * ∏ i, Mass i (word label i) := by
    let W i := (s ^ 2)⁻¹ * (C.ρ * Real.sqrt s) ^ f i *
      s ^ (∑ k, (word label i k).2.order)
    let V (i : Fin (r + 1)) (y : {y : Row i // i ≠ root → (y (pivot i)).2 = 0}) :=
      ‖coef i (word label i) y.val‖ * (if h : i = root then
        G (word label root) (fun k => y.val (Fin.cast (congrArg f h.symm) k)) else 1)
    have hV : 0 ≤ ∏ i, ∑ y, V i y := by
      refine Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) ?_
      split_ifs
      · exact mul_nonneg (mul_nonneg hs.le (hd _ _)) (Real.exp_pos _).le
      · exact zero_le_one
    have h := bound O hO hbgt T hT θ hθ J hstop j hj hz a ha root pivot anchor order label
      hl.1 hl.2 p₀ p₁ hp₀ hp₁ (fun i => coef i (word label i)) (fun i hi => hc i hi (word label i))
      (lift (word label root)) (d (word label root)) (hd _) (hproj _) (hlift _)
    refine h.trans ?_
    have hcount := witnessEndpoint_sampledQuadraticUnits_le a label order s C.ρ C.cΓ
      hs hρ C.cΓ_pos U (C.c₁ / C.cΓ) hU hΛ (Fintype.card Q[Γ] : ℝ) (by positivity)
    calc
      _ ≤ factor * (∏ i, W i) * ∏ i, ∑ y, V i y := by
        have hb : 0 ≤ trees * K * (f root : ℝ) * ∏ i, ∑ y, V i y := by positivity
        have h := mul_le_mul_of_nonneg_right hcount hb
        dsimp only [factor, W, word] at h ⊢
        convert h using 1 <;> ring
      _ = _ := by
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        dsimp only [Mass, W, V]
        congr 1
        apply Finset.sum_congr rfl
        intro y _
        split_ifs with h
        · subst i
          rfl
        · rfl
  calc
    _ ≤ ∑ label ∈ Finset.univ.filter Good, factor * ∏ i, Mass i (word label i) :=
      Finset.sum_le_sum fun label hl => hpoint label (Finset.mem_filter.mp hl).2
    _ ≤ ∑ label, factor * ∏ i, Mass i (word label i) := by
      have hf : 0 ≤ factor := by unfold factor; positivity
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun label _ _ => mul_nonneg hf (Finset.prod_nonneg fun i _ => hmass i (word label i)))
    _ = _ := by
      rw [← Finset.mul_sum, Fintype.prod_sum Mass]
      congr 1
      exact (jetKernelOneStepWordEquiv a JetLeg).sum_comp (fun L => ∏ i, Mass i (L i))

end TiltedIsing.Impl.Transfer
