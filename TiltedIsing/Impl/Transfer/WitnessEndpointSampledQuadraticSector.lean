-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFiniteHistory
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticShift
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticRootSum
import Mathlib.Tactic

/-! # The signed displacement bound summed on a fixed labelled sector -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped BigOperators Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Sum the physical quadratic contraction defect
over the positions of every field of a fixed ordered sector. The marked
word remains anchored at its original position when the ordinary
translations are summed. The only first-moment weight is on the marked
row. The two outgoing fields are read in the selected black and white
order, and the constants precede each torus, sector and marked row. -/
theorem witnessEndpoint_sampledQuadraticSector_sum_le_of_shellBudget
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
        (anchor : Q[Γ]) (order : Equiv.Perm (Fin 2))
        (label : Fin (q + q + 2) → JetLeg),
      let f i := (a.words i).length
      let b (i : Fin q) := Fin.castAdd 2 (Fin.castAdd q i)
      let w (i : Fin q) := Fin.castAdd 2 (Fin.natAdd q i)
      let e (i : Fin 2) := Fin.natAdd (q + q) (order i)
      (∀ i, (label (b i)).1.val % 2 = 0) →
      (∀ i, (label (w i)).1.val % 2 = 1) →
      ∀ (p₀ p₁ : FiniteVolumeBBFGrid Γ),
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₀) ≤ U * s →
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₁) ≤ U * s →
      let Row i := Fin (f i) → Unit × Q[Γ]
      ∀ (coef : (i : Fin (r + 1)) → Row i → ℂ),
      (∀ i, i ≠ root → ∀ y (x : Q[Γ]),
        ‖coef i (fun j => ((y j).1, (y j).2 + x))‖ = ‖coef i y‖) →
      ∀ (lift : Row root → Fin (f root) → ℤ × ℤ) (d : Row root → ℝ),
      (∀ y, 0 ≤ d y) →
      (∀ y k, ((lift y k : ℤ × ℤ) : Q[Γ]) = (y k).2 - anchor) →
      (∀ y k, momentumNorm (rgIntegerDisplacement (lift y k)) ≤ d y) →
      let G (y : Row root) := s * d y * Real.exp ((C.κ / 16) * Real.sqrt (s * d y))
      let V (i : Fin (r + 1)) (y : {y : Row i // i ≠ root → (y (pivot i)).2 = 0}) :=
        ‖coef i y.val‖ * (if h : i = root then G (fun k => y.val (Fin.cast (congrArg f h.symm) k))
          else 1)
      let pair (l m : JetLeg × Q[Γ]) := finiteVolumeBBFGridPairing Γ τ (O.normalizedShells j)
        (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)
      let idx (y : (i : Fin (r + 1)) → Row i) (k : Fin (q + q + 2)) :=
        (y (a.owner k) (a.wordSlot k)).2
      let base (y : (i : Fin (r + 1)) → Row i) (k : Fin (q + q + 2)) :=
        if a.owner k = root then anchor else idx y k
      let shift (y : (i : Fin (r + 1)) → Row i) (k : Fin (q + q + 2)) :=
        if h : a.owner k = root then lift (y root) (Fin.cast (congrArg f h) (a.wordSlot k))
        else 0
      let loc (z : Fin (q + q + 2) → Q[Γ]) (k : Fin (q + q + 2)) :=
        finiteVolumeBBFSiteLeg Γ (label k, z k)
      let A (z : Fin (q + q + 2) → Q[Γ]) :=
        finiteVolumeBBFGridBlack Γ τ (loc z (e 0)) p₀ *
          finiteVolumeBBFGridWhite Γ τ (loc z (e 1)) p₁
      let M (z : Fin (q + q + 2) → Q[Γ]) : Matrix (Fin q) (Fin q) ℂ :=
        fun i k => pair (label (b i), z (b i)) (label (w k), z (w k))
      let gu (y : (i : Fin (r + 1)) → Row i) (k : Fin (q + q + 2)) :=
        (τ (infraredLabelFlavor (label k).1) (shift y k))⁻¹
      let gv (y : (i : Fin (r + 1)) → Row i) (k : Fin (q + q + 2)) :=
        τ (infraredLabelFlavor (label k).1) (shift y k)
      let phase y := ((∏ i, gu y (b i)) * ∏ i, gv y (w i)) * (gu y (e 0) * gv y (e 1))
      let defect y := A (idx y) * renormalizedVertexCumulant a (M (idx y)) -
        (phase y)⁻¹ * (A (base y) * renormalizedVertexCumulant a (M (base y)))
      let B := (Fintype.card Q[Γ] : ℝ)⁻¹ * (U * s) ^ ((label (e 0)).2.order + (label (e 1)).2.order)
      let units := (C.cΓ * s) ^ q * s ^ ((∑ i, (label (b i)).2.order) + ∑ i, (label (w i)).2.order)
      let trees := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {p : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex p = i})) : ℝ)
      (∑ y, ‖(∏ i, coef i (y i)) * defect y‖) ≤
        (units * B * trees * K * (f root : ℝ) * ((C.c₁ / C.cΓ) / s ^ 2) ^ r) *
          ∏ i, ∑ y, V i y := by
  obtain ⟨ε, K, hε, hK, bound⟩ :=
    witnessEndpoint_sampledQuadraticAnchorShift_le_of_shellBudget D C H lo Imax cPlanar
      hH hlo hI hInv hcost U hU
  refine ⟨ε, K, hε, hK, ?_⟩
  intro κ₀ ρ₀ O hO hbgt T hT θ hθ J hstop j hj RN hz Γ s τ r q a ha root pivot anchor order label
    f b w e hb hw p₀ p₁ hp₀ hp₁ Row coef hc lift d hd hproj hlift G V pair idx base shift loc A M
    gu gv phase defect B units trees
  let c := units * B * trees * K * (f root : ℝ) * ((C.c₁ / C.cΓ) / s ^ 2) ^ r
  apply witnessEndpoint_fixedRootDefect_sum_le f root pivot coef hc defect G c
  intro y
  let X := {x : Fin (r + 1) → Q[Γ] // x root = 0}
  let R := witnessEndpointFixedRootEquiv f root pivot Unit Q[Γ]
  let coords (x : X) := R.symm (y, x)
  let localPos k := if a.owner k = root then anchor else ((y (a.owner k)).val (a.wordSlot k)).2
  let z k := if h : a.owner k = root then lift (y root).val (Fin.cast (congrArg f h) (a.wordSlot k))
    else 0
  have hr (x : X) : coords x root = (y root).val := by
    funext k
    change (_, ((y root).val k).2 + x.val root) = _
    rw [x.property, add_zero]
  have hzEq (x : X) (k : Fin (q + q + 2)) : shift (coords x) k = z k := by
    simp only [shift, z, hr]
  have hz0 (k : Fin (q + q + 2)) (h : a.owner k ≠ root) : z k = 0 := by
    simp [z, h]
  have hzD (k : Fin (q + q + 2)) :
      momentumNorm (rgIntegerDisplacement (z k)) ≤ d (y root).val := by
    by_cases h : a.owner k = root
    · simp only [z, dite_eq_left h]
      exact hlift _ _
    · rw [hz0 k h]
      simpa [rgIntegerDisplacement, momentumNorm] using hd (y root).val
  have hbase (x : X) (k : Fin (q + q + 2)) :
      base (coords x) k = localPos k + x.val (a.owner k) := by
    by_cases h : a.owner k = root
    · simp [base, localPos, h, x.property]
    · simp only [base, localPos, h, ite_false]
      rfl
  have hpos (x : X) (k : Fin (q + q + 2)) :
      idx (coords x) k = base (coords x) k + (z k : Q[Γ]) := by
    by_cases h : a.owner k = root
    · change (coords x (a.owner k) (a.wordSlot k)).2 = _
      rw [show base (coords x) k = anchor by simp [base, h]]
      simp only [z, dite_eq_left h, hproj]
      have hcoord (i : Fin (r + 1)) (hi : i = root) (u : Fin (f i)) :
          coords x i u = (y root).val (Fin.cast (congrArg f hi) u) := by
        subst i
        exact congrFun (hr x) u
      rw [hcoord _ h]
      abel
    · simp [base, h, hz0 k h]
  have ht (i z) : ‖τ i z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel i) (D.shell.p i) z * θ z‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have h := bound O hO hbgt T hT θ hθ J hstop j hj hz a ha root
    (label ∘ b) (label ∘ w) (z ∘ b) (z ∘ w) (localPos ∘ b) (localPos ∘ w)
    (d (y root).val) (hd _) hb hw (fun i hi => hz0 (b i) hi) (fun i hi => hz0 (w i) hi)
    (fun i => hzD (b i)) (fun i => hzD (w i)) order
    (finiteVolumeBBFSiteLeg Γ (label (e 0), localPos (e 0)))
    (finiteVolumeBBFSiteLeg Γ (label (e 1), localPos (e 1))) p₀ p₁ (z (e 0)) (z (e 1))
    (hz0 (e 0)) (hz0 (e 1)) (hzD (e 0)) (hzD (e 1)) hp₀ hp₁
  refine le_trans ?_ (h.trans_eq (by
    dsimp only [c, G, B, units, trees, s, Γ, f, finiteVolumeBBFSiteLeg, Function.comp_apply]
    ring))
  apply Finset.sum_le_sum
  intro x _
  have rephase := witnessEndpoint_sampledQuadraticDefect_norm_rephase a ha
    (M (idx (coords x))) (M (base (coords x)))
    (fun i => gu (coords x) (b i)) (fun i => gv (coords x) (w i))
    (A (idx (coords x))) (A (base (coords x))) (gu (coords x) (e 0)) (gv (coords x) (e 1))
    (fun i => by simp [gu, norm_inv, ht]) (fun i => ht _ _)
    (by simp [gu, norm_inv, ht]) (ht _ _)
  apply le_of_eq
  exact (show ‖defect (coords x)‖ = _ from rephase.symm).trans (by
    simp only [M, A, gu, gv, hzEq, hpos, hbase, loc, finiteVolumeBBFSiteLeg,
      Function.comp_apply, pair, mul_assoc, b, w, e, Γ, τ,
      GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex]
    ac_rfl)

end TiltedIsing.Impl.Transfer
