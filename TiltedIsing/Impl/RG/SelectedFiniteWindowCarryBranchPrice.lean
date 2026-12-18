-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowUncontractedCut
import TiltedIsing.Impl.Reference.PositionTorusDiracTrim
import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
import TiltedIsing.Impl.Reference.SmallDiscCarry
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation

/-! # The common price of the uncontracted carry on prepared words -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- An irrelevant cut has one carry branch. A relevant cut supported on
a contact atom gives no Taylor remainder. Its local readout is accounted
for by the separate restored rows. -/
@[expose] noncomputable def finiteWindowCarryBranchPrice
    {f m : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m dirs)
    (e : ℝ≥0∞) (_ : trim.Branch) : ℝ≥0∞ :=
  if 3 ≤ f/2 + (ordinaryJetOrder dirs + m) then (51/100 : ℝ≥0∞) * e else 0

/-- A common atomic carry price sums with exactly the contraction factor
51/100. The price only uses the labels and the common incoming bound. -/
theorem finiteWindowCarryBranchPrice_tsum_le
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim (f i) m (dirs i)) (e : I → ℝ≥0∞) :
    (∑' b : NativePositionTrimFamilyLabel trim, finiteWindowCarryBranchPrice (trim b.1) (e b.1) b.2) ≤
      (51/100 : ℝ≥0∞) * ∑' i, e i := by
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  change (∑' b : (trim i).Branch, finiteWindowCarryBranchPrice (trim i) (e i) b) ≤ _
  have hBranch (τ : NativePositionTrim (f i) m (dirs i)) :
      (∑' b : τ.Branch, finiteWindowCarryBranchPrice τ (e i) b) ≤ (51/100 : ℝ≥0∞) * e i := by
    cases τ with
    | keep h =>
      simp only [NativePositionTrim.Branch, finiteWindowCarryBranchPrice, if_pos h]
      rw [tsum_fintype, Fintype.sum_unique]
    | quadratic hf hm h | slope hf hm h | quartic hf hm h | marked hf hm h =>
      have hn : ¬ 3 ≤ f i/2 + (ordinaryJetOrder (dirs i) + m) := by omega
      simp only [finiteWindowCarryBranchPrice, if_neg hn, tsum_zero, zero_le]
  exact hBranch (trim i)

/-- The actual uncontracted singleton cut inherits the geometric carry
price of its incoming word through its signed torus reanchoring. -/
theorem selectedFiniteWindowUncontractedCut_branch_mass_le_of_preparedPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (z ζ : ℂ) (j : ℕ)
      (L : ℝ) (hL : 0 < L) (κ ρ : ℝ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let T := packet7InitialRadius D / 2 * L
      let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
      letI : Fact (0 < T) := ⟨hT⟩
      letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
      0 ≤ κ → κ ≤ κ₀ → ‖z‖ ≤ 1/2 → 1 ≤ R*L → 0 ≤ ρ →
      1 < R*T → ‖ζ⁻¹‖ ≤ 201/200 →
      ∀ {m : ℕ}, ∀ hm : m ≤ 2, ∀ {f src : Fin 1 → ℕ} {β : ∀ k, Fin (f k) → Bool × Bool}
        (K : NativePositionRetainedSubset (r := 0) f β), K.pairs = 0 →
        ∀ (dirs : ∀ k, Fin (f k) → List (Fin 2)),
          (∀ k l, (dirs k l).length ≤ 2) → (∀ k, 0 < f k) → src 0 = m →
          ∀ (keep : Fin m → Σ k, Fin (src k)) (U : ∀ k, VM (f k) (src k))
          [∀ k, IsFiniteMeasure (U k).variation],
          (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U 0).variation) < ⊤ →
          (¬ 3 ≤ f 0/2 + (ordinaryJetOrder (dirs 0) + m) →
            ∃ v, U 0 = VectorMeasure.dirac 0 v) →
          ∀ e : ℝ≥0∞, nativeJetMass T κ ρ R R (dirs 0) (U 0) ≤ e →
          let d := K.directions dirs
          let trim := nativePositionTrimOfPositiveAtMostTwo d K.degree_even K.degree_pos hm
          let ν := K.coefficient (selectedTorusGeometryAtRatio D z j L)
            0 dirs keep U (fun _ => 1) 1
          ∀ l : trim.Branch,
            nativeJetMass T κ ρ (R/2) (R/2) (trim.directions l)
              (ζ⁻¹^(K.degree/2) • trim.measure (nativePositionTrimGeometryT T R hR) ν l) ≤
                finiteWindowCarryBranchPrice trim e l := by
  obtain ⟨κ₀,hκ₀,H⟩ := selectedFiniteWindowUncontractedCut_mass_le_atRatio P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i z ζ j L hL κ ρ D R hR T hT hκ hcap hz hside hρ hRT hζ
    m hm f src β K hK dirs hd hf hsrc keep U _ hU hAtom e he d trim ν l
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hν : nativeJetMass T κ ρ R R d ν ≤ nativeJetMass T κ ρ R R (dirs 0) (U 0) :=
    H i z j L hL κ ρ hκ hcap hz hside hρ K hK dirs hd hf hsrc keep U hU
  have hAtomν (h : ¬ 3 ≤ K.degree/2 + (ordinaryJetOrder d + m)) :
      ∃ v, ν = VectorMeasure.dirac 0 v := by
    have hfK : K.degree = f 0 := by
      rw [K.degree_eq, Fin.sum_univ_one, K.slots_eq_univ_of_pairs_eq_zero hK, Finset.card_univ, Fintype.card_fin]
    have hOrder : ordinaryJetOrder d = ordinaryJetOrder (dirs 0) := by
      let : IsEmpty (Fin K.pairs) := Fin.isEmpty_iff.mpr hK
      have hh := K.pick.sum_comp (fun k : Σ k : Fin 1, Fin (f k) => (dirs k.1 k.2).length)
      simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
        Fintype.sum_sigma, Fin.sum_univ_one] at hh
      exact hh
    obtain ⟨v,hv⟩ := hAtom (by simpa only [hfK,hOrder] using h)
    exact ⟨_, K.coefficient_torus_oneVertex_dirac hK D z j L dirs keep U v hv⟩
  by_cases h : 3 ≤ K.degree/2 + (ordinaryJetOrder d + m)
  · have ht : trim = .keep h := by
      generalize trim = τ
      cases τ <;> first | rfl | omega
    rw [finiteWindowCarryBranchPrice, if_pos h]
    revert l
    rw [ht]
    intro l
    change nativeJetMass T κ ρ (R/2) (R/2) d (ζ⁻¹^(K.degree/2) • ν) ≤ _
    have hCarry := nativeLabelled_pretrimCarry_le_of_smallDisc K.degree_even d h T κ ρ R
      hρ hR ζ⁻¹ hζ ν
    have hSpatial : nativeJetMass T κ ρ (R/2) (R/2) d (ζ⁻¹^(K.degree/2) • ν) ≤
        nativeJetMass T κ ρ (R/2) R d (ζ⁻¹^(K.degree/2) • ν) := by
      letI : Nonempty (Slots K.degree m) := ⟨.inl ⟨0,K.degree_pos⟩⟩
      unfold nativeJetMass
      exact mul_le_mul' le_rfl (lintegral_mono (referencePlanar_scaledTorusSteinerWeight_mono
        T (R/2) R κ hT (half_pos hR) hR (div_le_self hR.le (by norm_num)) hκ))
    exact hSpatial.trans (hCarry.trans (mul_le_mul' le_rfl (hν.trans he)))
  · obtain ⟨a,ha⟩ := hAtomν h
    rw [finiteWindowCarryBranchPrice, if_neg h, ha,
      nativePositionTorusTrim_measure_dirac_eq_zero trim h T R hR hRT a l]
    simp [nativeJetMass]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
