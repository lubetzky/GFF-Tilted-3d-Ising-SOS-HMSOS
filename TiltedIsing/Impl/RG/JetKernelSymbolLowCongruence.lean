-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSymbolToLowForm
public import TiltedIsing.Impl.RG.JetKernelLowMomentumSelection
import Mathlib.Tactic

/-! # Symbol congruence of the actual factorial-normalized low form
 This implication includes the entire product
spectral integral, the actual summable first field, every derivative
word, all flavor words and the factorial normalization.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Equal physical symbols give the same complete derivative-word
integrand for every low choice of the remaining momenta. -/
theorem JetKernel.SymbolEquivalent.lowSectorFourier_jetSum_eq
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {K L : JetKernel p}
    (h : K.SymbolEquivalent R L) (hR : 0 < R) (hRπ : R < Real.pi)
    (n : ℕ) (φ : JetLowFamily R (n + 1)) (hφ : φ.SummableFirst)
    (α : Fin (n + 1) → Fin 4) (q : Fin n → ℂ) (hq : ∀ i, ‖q i‖ ≤ R) :
    (∑ m : Fin (n + 1) → JetMultiIndex,
      K.lowSectorFourier φ (fun i => (α i, m i)) q) =
    (∑ m : Fin (n + 1) → JetMultiIndex,
      L.lowSectorFourier φ (fun i => (α i, m i)) q) := by
  let P := jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))
  obtain ⟨k, hkπ, hrec, hfourier⟩ :=
    jetMomentum_centralRepresentative (-(P + jetRestMomentum α q))
  by_cases hk : momentumNorm k ≤ R
  · let qs : Fin (n + 1) → ℂ := Fin.cons (jetUnsignedCoordinates (α 0) k) q
    have hsig : jetSignedCoordinates (α 0) (qs 0) = k :=
      jetSigned_unsignedCoordinates _ _
    have hqrec : InfraredReciprocalMomentum
        (-(jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) +
          jetRestMomentum α (fun i => qs i.succ)) - jetSignedCoordinates (α 0) (qs 0)) := by
      simpa only [qs, Fin.cons_zero, Fin.cons_succ, jetSigned_unsignedCoordinates] using hrec
    have hh := h n α _ (jetPhysicalCarrier_selectedAnchor α q k hk hq hrec)
    have hK := K.lowSectorFourier_jetSum_eq_symbol n φ α qs hR hRπ hφ
      (hsig ▸ hkπ) hqrec
    have hL := L.lowSectorFourier_jetSum_eq_symbol n φ α qs hR hRπ hφ
      (hsig ▸ hkπ) hqrec
    simp only [qs, Fin.cons_succ] at hK hL
    rw [hK, hL, hh]
  · apply Finset.sum_congr rfl
    intro m _
    have hz : jetLatticeFourier (fun b => φ.jetValue 0 (α 0, m 0) b)
        (-(jetWordMomentum p (fun i => (α i, m i)) + jetRestMomentum α q)) = 0 := by
      change jetLatticeFourier (fun b => φ.jetValue 0 (α 0, m 0) b)
        (-(P + jetRestMomentum α q)) = 0
      rw [hfourier]
      exact ((φ 0 (α 0)).jet (m 0)).latticeFourier_eq_zero_of_radius_lt hR hRπ
        (hφ (α 0, m 0)) k hkπ (lt_of_not_ge hk)
    simp only [JetKernel.lowSectorFourier, hz, zero_mul]

/-- Equal physical symbols identify the actual low-sector forms after
all spectral integrals and derivative words have been summed. -/
theorem JetKernel.SymbolEquivalent.jetSum_sectorForm_eq
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {K L : JetKernel p}
    (h : K.SymbolEquivalent R L) (hR : 0 < R) (hRπ : R < Real.pi)
    (n : ℕ) (φ : JetLowFamily R (n + 1)) (hφ : φ.SummableFirst)
    (α : Fin (n + 1) → Fin 4)
    (hK : ∀ m : Fin (n + 1) → JetMultiIndex,
      Summable (fun z : RGAnchoredPositionTuple n =>
        ‖K.value (n + 1) (fun i => (α i, m i)) z.val‖))
    (hL : ∀ m : Fin (n + 1) → JetMultiIndex,
      Summable (fun z : RGAnchoredPositionTuple n =>
        ‖L.value (n + 1) (fun i => (α i, m i)) z.val‖)) :
    (∑ m : Fin (n + 1) → JetMultiIndex,
      K.sectorForm n (fun i => (α i, m i))
        (fun b => φ.jetValue 0 (α 0, m 0) b)
        (fun x => ∏ i : Fin n, φ.jetValue i.succ (α i.succ, m i.succ) (x i.succ))) =
    (∑ m : Fin (n + 1) → JetMultiIndex,
      L.sectorForm n (fun i => (α i, m i))
        (fun b => φ.jetValue 0 (α 0, m 0) b)
        (fun x => ∏ i : Fin n, φ.jetValue i.succ (α i.succ, m i.succ) (x i.succ))) := by
  rw [K.jetSum_sectorForm_eq_integral n φ α hK hφ,
    L.jetSum_sectorForm_eq_integral n φ α hL hφ]
  letI : ∀ i : Fin n, IsFiniteMeasure (φ i.succ (α i.succ)).spectralMeasure :=
    fun i => (φ i.succ (α i.succ)).finite
  have hs : ∀ᵐ q ∂φ.restMeasure α, ∀ i, ‖q i‖ ≤ R := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval
      (fun i : Fin n => (φ i.succ (α i.succ)).spectralMeasure) i).ae
      (φ i.succ (α i.succ)).support
  apply integral_congr_ae
  filter_upwards [hs] with q hq
  exact h.lowSectorFourier_jetSum_eq hR hRπ n φ hφ α q hq

/-- Decomposing field and derivative labels retains the exact factorial
normalization of the form; no alternating test is chosen independently. -/
theorem JetKernel.lowForm_eq_sum_jetSectors {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) :
    K.lowForm n φ = (Nat.factorial (n + 2) : ℂ)⁻¹ *
      ∑ α : Fin (n + 2) → Fin 4, ∑ m : Fin (n + 2) → JetMultiIndex,
        K.sectorForm (n + 1) (fun i => (α i, m i))
          (fun b => φ.jetValue 0 (α 0, m 0) b)
          (fun x => ∏ i : Fin (n + 1),
            φ.jetValue i.succ (α i.succ, m i.succ) (x i.succ)) := by
  unfold lowForm
  congr 1
  rw [← (Equiv.arrowProdEquivProdArrow (Fin (n + 2))
    (fun _ => Fin 4) (fun _ => JetMultiIndex)).symm.sum_comp
    (fun a => ∑' x : Fin (n + 2) → ℤ × ℤ,
      K.value (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro m _
  unfold sectorForm
  apply tsum_congr
  intro x
  rw [Fin.prod_univ_succ]
  change K.value (n + 2) (fun i => (α i, m i)) x *
      (φ.jetValue 0 (α 0, m 0) (x 0) *
        ∏ i : Fin (n + 1), φ.jetValue i.succ (α i.succ, m i.succ) (x i.succ)) =
    (K.value (n + 2) (fun i => (α i, m i)) x * φ.jetValue 0 (α 0, m 0) (x 0)) *
      ∏ i : Fin (n + 1), φ.jetValue i.succ (α i.succ, m i.succ) (x i.succ)
  exact (mul_assoc _ _ _).symm

/-- The symbol-to-form implication on the finite norm carrier.
All actual low families are allowed, including arbitrary finite measures
in every nonsummable leg. -/
theorem JetKernel.SymbolEquivalent.lowEquivalent_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {R κ ρ s : ℝ} {K L : JetKernel p}
    (h : K.SymbolEquivalent R L) (hR : 0 < R) (hRπ : R < Real.pi)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) : K.LowEquivalent R L := by
  intro n φ hφ
  rw [K.lowForm_eq_sum_jetSectors n φ, L.lowForm_eq_sum_jetSectors n φ]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  exact h.jetSum_sectorForm_eq hR hRπ (n + 1) φ hφ α
    (fun m => hK.pinned_summable hκ hρ hs n _)
    (fun m => hL.pinned_summable hκ hρ hs n _)

end TiltedIsing.Impl.RG
