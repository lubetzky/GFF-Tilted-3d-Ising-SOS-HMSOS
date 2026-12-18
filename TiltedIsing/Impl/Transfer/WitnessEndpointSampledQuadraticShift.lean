-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledMatchedForestBothShifts
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCumulantShift
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledExternalSlots
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCumulantMass
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticUnits
import TiltedIsing.Impl.RG.FirstTreesOccurrencePartition
import Mathlib.Tactic

/-! # Rooted quadratic comparison with both external fields shifted -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The contracted occurrences plus the two
surviving fields account for exactly the degree of the marked word. -/
private theorem witnessEndpoint_quadraticMarkedSlotCount
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 2))
    (root : Fin (r + 1)) (order : Equiv.Perm (Fin 2)) :
    let capacity := Nat.card {p : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex p = root}
    let ext (i : Fin 2) := a.owner (Fin.natAdd (q + q) (order i))
    capacity + (if ext 0 = root then 1 else 0) + (if ext 1 = root then 1 else 0) =
      (a.words root).length := by
  classical
  intro capacity ext
  let E : ((Fin q ⊕ Fin q) ⊕ Fin 2) ≃ Fin (q + q + 2) :=
    (Equiv.sumCongr finSumFinEquiv order).trans finSumFinEquiv
  let P (j : (Fin q ⊕ Fin q) ⊕ Fin 2) :=
    Sum.elim (Sum.elim a.blackVertex a.whiteVertex) ext j = root
  have hE (j : (Fin q ⊕ Fin q) ⊕ Fin 2) : P j ↔ a.owner (E j) = root := by
    rcases j with (j | j) | j <;> rfl
  have hCard : Nat.card {j // P j} = (a.words root).length := by
    rw [Nat.card_congr (Equiv.subtypeEquiv E (p := P) (q := fun j => a.owner j = root) hE),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : (Finset.univ.filter (fun j => a.owner j = root)) =
        (a.words root).toFinset := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        firstTreeOccurrence_mem_word_iff]
    rw [heq, List.toFinset_card_of_nodup (firstTreeOccurrenceWord_nodup a root)]
  rw [Nat.card_congr (Equiv.subtypeSum (p := P)), Nat.card_sum] at hCard
  have hExt : Nat.card {j : Fin 2 // ext j = root} =
      (if ext 0 = root then 1 else 0) + (if ext 1 = root then 1 else 0) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h := (Finset.sum_boole (R := ℕ) (fun j : Fin 2 => ext j = root) Finset.univ).symm
    simpa only [Nat.cast_id, Fin.sum_univ_two] using h
  change capacity + Nat.card {j : Fin 2 // ext j = root} = _ at hCard
  rw [hExt, ← add_assoc] at hCard
  exact hCard

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. At a fixed marked row and field selection, move
all marked occurrences to the source anchor in the signed sampled
quadratic readout. Either external occurrence order is accepted.
The external Fourier factors and the full internal cumulant
are compared together. Each shifted slot costs at most one
first moment and only marked occurrences enter that count. The
constants are chosen before the sampled member and the torus. -/
theorem witnessEndpoint_sampledQuadraticAnchorShift_le_of_shellBudget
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
          ∀ (root : Fin (r + 1)) (left right : Fin q → JetLeg)
            (u v : Fin q → ℤ × ℤ) (l w : Fin q → Q[Γ]) (d : ℝ), 0 ≤ d →
          (∀ i, (left i).1.val % 2 = 0) →
          (∀ i, (right i).1.val % 2 = 1) →
          (∀ i, a.blackVertex i ≠ root → u i = 0) →
          (∀ i, a.whiteVertex i ≠ root → v i = 0) →
          (∀ i, momentumNorm (rgIntegerDisplacement (u i)) ≤ d) →
          (∀ i, momentumNorm (rgIntegerDisplacement (v i)) ≤ d) →
          let X := {x : Fin (r + 1) → Q[Γ] // x root = 0}
          let Lpos (x : X) i := l i + x.val (a.blackVertex i)
          let Rpos (x : X) k := w k + x.val (a.whiteVertex k)
          let pair (l r : JetLeg × Q[Γ]) := finiteVolumeBBFGridPairing Γ τ (O.normalizedShells j)
            (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ r)
          let M (x : X) : Matrix (Fin q) (Fin q) ℂ :=
            fun i k => pair (left i, Lpos x i) (right k, Rpos x k)
          let M' (x : X) : Matrix (Fin q) (Fin q) ℂ :=
            fun i k => (τ (infraredLabelFlavor (left i).1) (u i))⁻¹ *
              τ (infraredLabelFlavor (right k).1) (v k) *
              pair (left i, Lpos x i + (u i : Q[Γ])) (right k, Rpos x k + (v k : Q[Γ]))
          let L := (C.c₁ / C.cΓ) / s ^ 2
          let capacity i := Nat.card {p : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex p = i}
          ∀ (order : Equiv.Perm (Fin 2)),
          let ext i := a.owner (Fin.natAdd (q + q) (order i))
          ∀ (black white : FiniteVolumeBBFGridLeg Γ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
            (z₀ z₁ : ℤ × ℤ),
          (ext 0 ≠ root → z₀ = 0) → (ext 1 ≠ root → z₁ = 0) →
          momentumNorm (rgIntegerDisplacement z₀) ≤ d →
          momentumNorm (rgIntegerDisplacement z₁) ≤ d →
          momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₀) ≤ U * s →
          momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₁) ≤ U * s →
          let blackAt (x : X) := (black.1, black.2.1, black.2.2 + x.val (ext 0))
          let whiteAt (x : X) := (white.1, white.2.1, white.2.2 + x.val (ext 1))
          let E (x : X) := finiteVolumeBBFGridBlack Γ τ (blackAt x) p₀ *
            finiteVolumeBBFGridWhite Γ τ (whiteAt x) p₁
          let E' (x : X) :=
            ((τ black.1 z₀)⁻¹ * finiteVolumeBBFGridBlack Γ τ
              (black.1, black.2.1, (blackAt x).2.2 + (z₀ : Q[Γ])) p₀) *
            (τ white.1 z₁ * finiteVolumeBBFGridWhite Γ τ
              (white.1, white.2.1, (whiteAt x).2.2 + (z₁ : Q[Γ])) p₁)
          let B := (Fintype.card Q[Γ] : ℝ)⁻¹ * (U * s) ^ (black.2.1.order + white.2.1.order)
          let units := (C.cΓ * s) ^ q * s ^ ((∑ i, (left i).2.order) + ∑ i, (right i).2.order)
          (∑ x : X, ‖E' x * renormalizedVertexCumulant a (M' x) -
              E x * renormalizedVertexCumulant a (M x)‖) ≤
            units * (B * (Nat.card (JetKernelOneStepAssignedWickTrees capacity) : ℝ) *
              (K * ((a.words root).length : ℝ) * (s * d * Real.exp ((C.κ / 16) * Real.sqrt (s * d))) * L ^ r)) := by
  classical
  obtain ⟨ε, K, hε, hK, hInternal⟩ :=
    witnessEndpoint_sampledCumulantAnchorSum_le_of_shellBudget D C H lo Imax cPlanar
      hH hlo hI hInv hcost
  refine ⟨ε, max K U, hε, hK.trans_le (le_max_left _ _), ?_⟩
  intro κ₀ ρ₀ O hO hBudget T hT θ hθ J hstop j hj RN hz Γ s τ r q a heven root
    left right u v l w d hd hl hr hu hv hdu hdv X Lpos Rpos pair M M' L capacity order ext black white p₀ p₁
    z₀ z₁ hz₀ hz₁ hd₀ hd₁ hp₀ hp₁ blackAt whiteAt E E' B units
  let P := finiteVolumeJetBBFUnitPairing Γ τ (O.normalizedShells j) s (C.cΓ * s)
  let G (x : X) : Matrix (Fin q) (Fin q) ℂ :=
    fun i k => P (left i, Lpos x i) (right k, Rpos x k)
  let G' (x : X) : Matrix (Fin q) (Fin q) ℂ :=
    fun i k => (τ (infraredLabelFlavor (left i).1) (u i))⁻¹ *
      τ (infraredLabelFlavor (right k).1) (v k) *
      P (left i, Lpos x i + (u i : Q[Γ])) (right k, Rpos x k + (v k : Q[Γ]))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hL : 0 ≤ L := by dsimp only [L]; positivity [C.c₁_pos, C.cΓ_pos]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hτ (i z) : ‖τ i z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel i) (D.shell.p i) z * θ z‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  obtain ⟨_, _, _, hline, A, B', hGram, hA, hB'⟩ :=
    hBudget.2.2 T hT θ hθ J hstop j hj
  have hunweighted (l r : JetLeg) : (∑ x : Q[Γ], ‖P (l, x) (r, 0)‖) ≤ L := by
    refine le_trans ?_ (by simpa only [tsum_fintype] using hline l r)
    apply Finset.sum_le_sum
    intro x _
    apply le_mul_of_one_le_right (norm_nonneg _)
    exact Real.one_le_exp (mul_nonneg (half_pos C.κ_pos).le (Real.sqrt_nonneg _))
  have hmass := witnessEndpoint_sampledCumulantAnchorMass_le Γ τ (O.normalizedShells j)
    s (C.cΓ * s) L hL A B' hA hB' a heven root left right l w hGram hunweighted
  have hdiff := hInternal O hO hBudget T hT θ hθ J hstop j hj hz a heven root left right
    u v l w d hd hu hv hdu hdv
  let gain := s * d * Real.exp ((C.κ / 16) * Real.sqrt (s * d))
  let m₀ : ℝ := if ext 0 = root then 1 else 0
  let m₁ : ℝ := if ext 1 = root then 1 else 0
  have hg : 0 ≤ gain := by dsimp only [gain]; positivity
  have hge : s * d ≤ gain :=
    le_mul_of_one_le_right (mul_nonneg hs.le hd)
      (Real.one_le_exp (by positivity [C.κ_pos]))
  have hshift₀ : momentumNorm (rgIntegerDisplacement z₀) ≤ d * m₀ := by
    by_cases h : ext 0 = root
    · simpa only [m₀, ite_eq_left h, mul_one] using hd₀
    · simp [m₀, h, hz₀ h, rgIntegerDisplacement, momentumNorm]
  have hshift₁ : momentumNorm (rgIntegerDisplacement z₁) ≤ d * m₁ := by
    by_cases h : ext 1 = root
    · simpa only [m₁, ite_eq_left h, mul_one] using hd₁
    · simp [m₁, h, hz₁ h, rgIntegerDisplacement, momentumNorm]
  let wave := Complex.exp (Complex.I * (sourceEndpointPhase
    (finiteVolumeBBFGridMomentum Γ τ p₀) (finiteVolumeBBFGridMomentum Γ τ p₁)
    (rgIntegerDisplacement z₀) (rgIntegerDisplacement z₁) : ℂ))
  have hphase (x : X) := witnessEndpoint_sampledQuadraticExternalShift Γ τ hτ
    (blackAt x) (whiteAt x) p₀ p₁ z₀ z₁
  have hW (x : X) : E' x = wave * E x := (hphase x).1
  have hW₁ : ‖wave‖ = 1 := (hphase ⟨0, rfl⟩).2.1
  have hm₀ : 0 ≤ m₀ := by dsimp only [m₀]; split <;> norm_num
  have hm₁ : 0 ≤ m₁ := by dsimp only [m₁]; split <;> norm_num
  have hm : 0 ≤ m₀ + m₁ := add_nonneg hm₀ hm₁
  have hphaseBound : ‖wave - 1‖ ≤ U * (m₀ + m₁) * gain := by
    refine (hphase ⟨0, rfl⟩).2.2.trans ?_
    calc
      _ ≤ (U * s) * (d * m₀) + (U * s) * (d * m₁) :=
        add_le_add (mul_le_mul hp₀ hshift₀ (momentumNorm_nonneg _) (by positivity))
          (mul_le_mul hp₁ hshift₁ (momentumNorm_nonneg _) (by positivity))
      _ = U * (m₀ + m₁) * (s * d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hge (by positivity)
  have hE (x : X) : ‖E x‖ ≤ B :=
    witnessEndpoint_sampledQuadraticExternalWeight_le Γ τ (blackAt x) (whiteAt x) p₀ p₁
      (U * s) (by positivity) hp₀ hp₁
  let base (x : X) := renormalizedVertexCumulant a (G x)
  let moved (x : X) := renormalizedVertexCumulant a (G' x)
  have hphysical (x : X) : E' x * renormalizedVertexCumulant a (M' x) -
      E x * renormalizedVertexCumulant a (M x) = (units : ℂ) * (E' x * moved x - E x * base x) := by
    have h := witnessEndpoint_sampledCumulantReadout_sub_eq_unit_mul Γ τ (O.normalizedShells j)
      s (C.cΓ * s) hs (mul_pos C.cΓ_pos hs) a heven left right hl hr (Lpos x) (Rpos x)
      (fun i => Lpos x i + (u i : Q[Γ])) (fun k => Rpos x k + (v k : Q[Γ]))
      (fun i => (τ (infraredLabelFlavor (left i).1) (u i))⁻¹)
      (fun k => τ (infraredLabelFlavor (right k).1) (v k)) (E x) (E' x)
    simpa only [units, Complex.ofReal_mul, Complex.ofReal_pow] using h
  have hunits : 0 ≤ units := by dsimp only [units]; positivity [C.cΓ_pos]
  simp_rw [hphysical, norm_mul, Complex.norm_of_nonneg hunits]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hunits
  let N := (Nat.card (JetKernelOneStepAssignedWickTrees capacity) : ℝ)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hpoint (x : X) : ‖E' x * moved x - E x * base x‖ ≤
      B * ‖moved x - base x‖ + (B * (U * (m₀ + m₁) * gain)) * ‖base x‖ := by
    have hsplit : E' x * moved x - E x * base x =
        (wave * E x) * (moved x - base x) + ((wave - 1) * E x) * base x := by
      rw [hW]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, hW₁, one_mul]
    rw [mul_comm (‖wave - 1‖), mul_assoc (‖E x‖), ← mul_assoc (‖E x‖)]
    exact add_le_add (mul_le_mul_of_nonneg_right (hE x) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (hE x) hphaseBound (norm_nonneg _) hB) (norm_nonneg _))
  calc
    _ ≤ B * (∑ x : X, ‖moved x - base x‖) +
        (B * (U * (m₀ + m₁) * gain)) * (∑ x : X, ‖base x‖) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => hpoint x
    _ ≤ B * (N * (K * (capacity root : ℝ) * gain * L ^ r)) +
        (B * (U * (m₀ + m₁) * gain)) * (N * L ^ r) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hdiff hB)
      exact mul_le_mul_of_nonneg_left hmass (mul_nonneg hB (mul_nonneg (mul_nonneg hU hm) hg))
    _ = B * N * ((K * (capacity root : ℝ) + U * (m₀ + m₁)) * gain * L ^ r) := by ring
    _ ≤ B * N * ((max K U * (capacity root : ℝ) + max K U * (m₀ + m₁)) *
        gain * L ^ r) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hg) (pow_nonneg hL _))
        (mul_nonneg hB hN)
      · exact mul_le_mul_of_nonneg_right (le_max_left K U) (Nat.cast_nonneg _)
      · exact mul_le_mul_of_nonneg_right (le_max_right K U) hm
    _ = _ := by
      have hmNat := witnessEndpoint_quadraticMarkedSlotCount a root order
      have hmReal : (capacity root : ℝ) + m₀ + m₁ = ((a.words root).length : ℝ) := by
        dsimp only at hmNat
        dsimp only [capacity, m₀, m₁, ext]
        exact_mod_cast hmNat
      rw [← hmReal]
      dsimp only [N, gain]
      ring

end TiltedIsing.Impl.Transfer
