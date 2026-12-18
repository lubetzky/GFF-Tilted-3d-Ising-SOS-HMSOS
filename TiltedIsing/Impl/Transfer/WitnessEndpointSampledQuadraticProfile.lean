-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticSectorLabelSum
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSignedQuadratic
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticSignedDefect
import Mathlib.Tactic

/-! # Quadratic displacement bounds with prescribed complete-word colours -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Bound the sum of absolute signed displacement defects in one
ordered colour sector. Each input is charged only its mass in the
prescribed complete-word colour profile. This allows summation over
retained choices without a factor counting the colour profiles. The
constants precede the torus, character, and insertion. -/
theorem witnessEndpoint_sampledQuadraticProfile_le_of_shellBudget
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
      ∀ {r q k : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + k))
        (hk : k = 2), (∀ i, Even (a.words i).length) →
      ∀ (root : Fin (r + 1))
        (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (anchor : Q[Γ]) (order : Equiv.Perm (Fin 2)),
      let f i := (a.words i).length
      let b (i : Fin q) := Fin.castAdd k (Fin.castAdd q i)
      let w (i : Fin q) := Fin.castAdd k (Fin.natAdd q i)
      let ext (i : Fin 2) := Fin.natAdd (q + q) (Fin.cast hk.symm i)
      let e (i : Fin 2) := ext (order i)
      ∀ (p₀ p₁ : FiniteVolumeBBFGrid Γ),
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₀) ≤ U * s →
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₁) ≤ U * s →
      let Row i := Fin (f i) → Unit × Q[Γ]
      let Word i := Fin (f i) → JetLeg
      ∀ (profile : (i : Fin (r + 1)) → Fin (f i) → Bool),
      let Color (i) (L : Word i) := (fun k => decide ((L k).1.val % 2 = 0)) = profile i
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
      let word (label : Fin (q + q + k) → JetLeg) (i : Fin (r + 1)) : Word i :=
        fun k => label ((a.words i).get k)
      let Good (label : Fin (q + q + k) → JetLeg) :=
        (∀ i, (label (b i)).1.val % 2 = 0) ∧ (∀ i, (label (w i)).1.val % 2 = 1)
      let pair (l m : JetLeg × Q[Γ]) := finiteVolumeBBFGridPairing Γ τ (O.normalizedShells j)
        (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)
      let idx (y : (i : Fin (r + 1)) → Row i) (u : Fin (q + q + k)) :=
        (y (a.owner u) (a.wordSlot u)).2
      let base (y : (i : Fin (r + 1)) → Row i) (u : Fin (q + q + k)) :=
        if a.owner u = root then anchor else idx y u
      let shift label (y : (i : Fin (r + 1)) → Row i) (u : Fin (q + q + k)) :=
        if h : a.owner u = root then lift (word label root) (y root) (Fin.cast (congrArg f h) (a.wordSlot u))
        else 0
      let M label (z : Fin (q + q + k) → Q[Γ]) : Matrix (Fin q) (Fin q) ℂ :=
        fun i k => pair (label (b i), z (b i)) (label (w k), z (w k))
      let gu label (y : (i : Fin (r + 1)) → Row i) (u : Fin (q + q + k)) :=
        (τ (infraredLabelFlavor (label u).1) (shift label y u))⁻¹
      let gv label (y : (i : Fin (r + 1)) → Row i) (u : Fin (q + q + k)) :=
        τ (infraredLabelFlavor (label u).1) (shift label y u)
      let phase label y := ∏ k, if (label k).1.val % 2 = 0 then gu label y k else gv label y k
      let trees := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {p : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex p = i})) : ℝ)
      let factor := (s / (Fintype.card Q[Γ] : ℝ)) * ((max 1 U) ^ 4 / C.ρ ^ 2) *
        (C.c₁ / C.cΓ) ^ r * (Real.sqrt C.cΓ / C.ρ) ^ (q + q) * trees * K * (f root : ℝ)
      ∀ (t : ℂ),
      let Mixed (label : Fin (q + q + k) → JetLeg) :=
        Good label ∧ (label (e 0)).1.val % 2 = 0 ∧ (label (e 1)).1.val % 2 ≠ 0
      let signed label (z : Fin (q + q + k) → Q[Γ]) :=
        renormalizedVertexCumulant a (M label z) *
          witnessEndpointSampledOrderedPair Γ τ p₀ p₁
            (fun i : Fin 2 => (label (ext i), z (ext i)))
      let term label (y : (i : Fin (r + 1)) → Row i) :=
        (∏ i, coef i (word label i) (y i)) * (t ^ 2 * signed label (idx y)) -
          (∏ i, coef i (word label i) (y i)) *
            (t ^ 2 * ((phase label y)⁻¹ * signed label (base y)))
      let Eligible label := Mixed label ∧ ∀ i, Color i (word label i)
      (∑ label ∈ Finset.univ.filter Eligible, ∑ y, ‖term label y‖) ≤
        ‖t‖ ^ 2 * (factor * ∏ i, ∑ L ∈ Finset.univ.filter (Color i), Mass i L) := by
  obtain ⟨ε, K, hε, hK, bound⟩ :=
    witnessEndpoint_sampledQuadraticSector_labelSum_le_of_shellBudget D C H lo Imax cPlanar
      hH hlo hI hInv hcost U hU
  refine ⟨ε, K, hε, hK, ?_⟩
  intro κ₀ ρ₀ O hO hbgt T hT θ hθ J hstop j hj RN hz Γ s τ r q k a hk
  subst k
  intro ha root pivot anchor order
    f b w ext e p₀ p₁ hp₀ hp₁ Row Word profile Color coef hc lift d hd hproj hlift G Mass word Good pair idx base
    shift M gu gv phase trees factor t Mixed signed term Eligible
  let masked (i : Fin (r + 1)) (L : Word i) (y : Row i) := if Color i L then coef i L y else 0
  have hmasked (i : Fin (r + 1)) (hi : i ≠ root) (L : Word i) (y : Row i) (x : Q[Γ]) :
      ‖masked i L (fun j => ((y j).1, (y j).2 + x))‖ = ‖masked i L y‖ := by
    by_cases h : Color i L
    · simpa only [masked, ite_eq_left h] using hc i hi L y x
    · simp only [masked, ite_eq_right h]
  let maskedMass (i : Fin (r + 1)) (L : Word i) := if Color i L then Mass i L else 0
  have hmass (i : Fin (r + 1)) (L : Word i) :
      (s ^ 2)⁻¹ * (C.ρ * Real.sqrt s) ^ f i * s ^ (∑ k, (L k).2.order) *
        (∑ y : {y : Row i // i ≠ root → (y (pivot i)).2 = 0},
          ‖masked i L y.val‖ * (if h : i = root then
            G (fun k => L (Fin.cast (congrArg f h.symm) k))
              (fun k => y.val (Fin.cast (congrArg f h.symm) k)) else 1)) = maskedMass i L := by
    by_cases h : Color i L
    · simp only [masked, maskedMass, ite_eq_left h, Mass]
    · simp only [masked, maskedMass, ite_eq_right h, norm_zero, zero_mul, Finset.sum_const_zero, mul_zero]
  let A (label : Fin (q + q + 2) → JetLeg) (z : Fin (q + q + 2) → Q[Γ]) :=
    finiteVolumeBBFGridBlack Γ τ (finiteVolumeBBFSiteLeg Γ (label (e 0), z (e 0))) p₀ *
      finiteVolumeBBFGridWhite Γ τ (finiteVolumeBBFSiteLeg Γ (label (e 1), z (e 1))) p₁
  let phaseParts label y := ((∏ i, gu label y (b i)) * ∏ i, gv label y (w i)) *
    (gu label y (e 0) * gv label y (e 1))
  let defect label y := A label (idx y) * renormalizedVertexCumulant a (M label (idx y)) -
    (phaseParts label y)⁻¹ * (A label (base y) * renormalizedVertexCumulant a (M label (base y)))
  have hpoint (label : Fin (q + q + 2) → JetLeg) (hl : Mixed label)
      (y : (i : Fin (r + 1)) → Row i) :
      ‖term label y‖ = ‖t‖ ^ 2 * ‖(∏ i, coef i (word label i) (y i)) * defect label y‖ := by
    have hphase : phase label y = phaseParts label y :=
      witnessEndpoint_sampledQuadraticPhase_eq_slotProduct label order (gu label y) (gv label y)
        hl.1.1 hl.1.2 hl.2.1 hl.2.2
    simp only [term, hphase]
    exact witnessEndpoint_sampledSignedQuadraticDefect_norm Γ τ p₀ p₁ a (M label (idx y)) (M label (base y))
      (fun i => (label (Fin.natAdd (q + q) i), idx y (Fin.natAdd (q + q) i)))
      (fun i => (label (Fin.natAdd (q + q) i), base y (Fin.natAdd (q + q) i)))
      (fun _ => rfl) order hl.2.1 hl.2.2 (∏ i, coef i (word label i) (y i)) t
      (fun i => gu label y (b i)) (fun i => gv label y (w i)) (gu label y (e 0)) (gv label y (e 1))
  have hsubset : Finset.univ.filter Eligible ⊆ Finset.univ.filter Good := by
    intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.1.1⟩
  calc
    _ = ‖t‖ ^ 2 * ∑ label ∈ Finset.univ.filter Eligible,
        ∑ y, ‖(∏ i, masked i (word label i) (y i)) * defect label y‖ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      obtain ⟨hmix, hc⟩ := (Finset.mem_filter.mp hl).2
      have hw (y : (i : Fin (r + 1)) → Row i) :
          (∏ i, masked i (word l i) (y i)) = ∏ i, coef i (word l i) (y i) :=
        Finset.prod_congr rfl fun i _ => ite_eq_left (hc i)
      exact Finset.sum_congr rfl fun y _ => by
        rw [hw]
        exact hpoint l hmix y
    _ ≤ ‖t‖ ^ 2 * ∑ label ∈ Finset.univ.filter Good,
        ∑ y, ‖(∏ i, masked i (word label i) (y i)) * defect label y‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun l _ _ => Finset.sum_nonneg fun y _ => norm_nonneg _)) (sq_nonneg _)
    _ ≤ ‖t‖ ^ 2 * (factor * ∏ i, ∑ L, maskedMass i L) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have h := bound O hO hbgt T hT θ hθ J hstop j hj hz a ha root pivot anchor order p₀ p₁ hp₀ hp₁
        masked hmasked lift d hd hproj hlift
      change (∑ label ∈ Finset.univ.filter Good,
        ∑ y, ‖(∏ i, masked i (word label i) (y i)) * defect label y‖) ≤
        factor * ∏ i, ∑ L, (s ^ 2)⁻¹ * (C.ρ * Real.sqrt s) ^ f i * s ^ (∑ k, (L k).2.order) *
          ∑ y : {y : Row i // i ≠ root → (y (pivot i)).2 = 0},
            ‖masked i L y.val‖ * (if h : i = root then
              G (fun k => L (Fin.cast (congrArg f h.symm) k))
                (fun k => y.val (Fin.cast (congrArg f h.symm) k)) else 1) at h
      simpa only [hmass] using h
    _ = _ := by
      simp only [maskedMass, Finset.sum_filter]

end TiltedIsing.Impl.Transfer
