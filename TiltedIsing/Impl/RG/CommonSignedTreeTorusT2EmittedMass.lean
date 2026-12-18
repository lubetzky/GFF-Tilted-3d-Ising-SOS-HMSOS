-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedRoots
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionSectorEnvelope
import Mathlib.Tactic

/-! # Absolute degree and position sums for the native field output -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Lozenge
open scoped Topology

private theorem physicalT2_geometric_reserve (M K : ℝ) :
    let a (k : ℕ) := M * (1/4 : ℝ)^(k+2) + K * (1/2 : ℝ)^(k+2)
    Summable a ∧ (∑' k, a k) = M/12 + K/2 := by
  intro a
  have hg (v : ℝ) (hv : 0 ≤ v) (hv' : v < 1) (c : ℝ) :
      Summable (fun k : ℕ => c * v^(k+2)) ∧
      (∑' k : ℕ, c * v^(k+2)) = c * v^2 / (1-v) := by
    have he (k : ℕ) : (c*v^2)*v^k = c*v^(k+2) := by rw [pow_add]; ring
    have hgeom : Summable (fun k : ℕ => v^k) := summable_geometric_of_lt_one hv hv'
    refine ⟨(hgeom.mul_left (c*v^2)).congr he,?_⟩
    calc
      (∑' k : ℕ, c*v^(k+2)) = ∑' k : ℕ, (c*v^2)*v^k := tsum_congr fun k => (he k).symm
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hv hv',div_eq_mul_inv]
  obtain ⟨h₁,h₁'⟩ := hg (1/4) (by norm_num) (by norm_num) M
  obtain ⟨h₂,h₂'⟩ := hg (1/2) (by norm_num) (by norm_num) K
  refine ⟨h₁.add h₂,?_⟩
  unfold a
  rw [Summable.tsum_add h₁ h₂,h₁',h₂']
  norm_num
  ring

private theorem physicalT2_mass_from_degree_bounds
    {Z : ℕ → Type} {I : Type} (row : (k : ℕ) → Z k × I → ℝ)
    (weight : ℕ → ℝ) (mass : ((Σ k, Z k) × I) → ℝ) (marked K : ℝ)
    {q : ℕ → ℝ} (hq : ∀ k, weight k * q k = (1/4 : ℝ)^(k+2))
    (hrow : ∀ k, Summable (row k) ∧ (∑' z, row k z) ≤ q k * (marked + (2 : ℝ)^(k+2)*K))
    (h₀ : ∀ k u, 0 ≤ weight k * row k u)
    (hm : ∀ k z i, weight k * row k (z,i) = mass (⟨k,z⟩,i))
    (hw : ∀ k, 0 ≤ weight k) :
    Summable mass ∧ (∑' z, mass z) ≤ marked/12 + K/2 := by
  let a (k : ℕ) := marked * (1/4 : ℝ)^(k+2) + K * (1/2 : ℝ)^(k+2)
  obtain ⟨ha,hSumA⟩ := physicalT2_geometric_reserve marked K
  let R (z : Σ k, Z k × I) := weight z.1 * row z.1 z.2
  have hbound (k : ℕ) : (∑' z, R ⟨k,z⟩) ≤ a k := by
    change (∑' z, weight k * row k z) ≤ _
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left (hrow k).2 (hw k)).trans_eq ?_
    rw [← mul_assoc, hq]
    unfold a
    have hr : (1/4 : ℝ)^(k+2) * (2 : ℝ)^(k+2) = (1/2 : ℝ)^(k+2) := by
      rw [← mul_pow]
      norm_num
    rw [mul_add, ← mul_assoc ((1/4 : ℝ)^(k+2)), hr]
    ring
  have hDegree : Summable (fun k => ∑' z, R ⟨k,z⟩) :=
    ha.of_nonneg_of_le (fun k => tsum_nonneg fun z => h₀ k z) hbound
  have hR₀ (z : Σ k, Z k × I) : 0 ≤ R z := h₀ z.1 z.2
  have hFiber (k : ℕ) : Summable (fun z : Z k × I => R ⟨k,z⟩) :=
    (hrow k).1.mul_left (weight k)
  have hR : Summable R := (summable_sigma_of_nonneg hR₀).mpr ⟨hFiber,hDegree⟩
  let e : ((Σ k, Z k) × I) ≃ (Σ k, Z k × I) :=
    { toFun := fun z => ⟨z.1.1,z.1.2,z.2⟩
      invFun := fun z => (⟨z.1,z.2.1⟩,z.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he (z) : R (e z) = mass z := hm z.1.1 z.1.2 z.2
  have hS : Summable (R ∘ e) := e.summable_iff.mpr hR
  refine ⟨hS.congr he,?_⟩
  calc
    (∑' z, mass z) = ∑' z, R (e z) := tsum_congr (fun z => (he z).symm)
    _ = ∑' z, R z := e.tsum_eq R
    _ = ∑' k, ∑' z, R ⟨k,z⟩ := hR.tsum_sigma
    _ ≤ ∑' k, a k := hDegree.tsum_le_tsum hbound ha
    _ = _ := hSumA

/-- The native output spends a factor two per emitted field on the
retained-slot count. A quarter of the incoming degree radius leaves
a geometric reserve for the joint degree and root sum. -/
theorem physicalT2_emittedEnvelope_mass_of_sectors
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ x : ℝ} {m : ℕ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hτ : Real.sqrt Cg / ρ ≤ 1/8)
    (hsmall : 2*(Ci/Cg)*x < 1)
    (B : SourceWord → Raw)
    (hB : ∀ (t : Pt) w n a x,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖B w n a x‖)
    (hSector : ∀ {l : ℕ}, l ≤ m → ∀ typ : Fin l → Fin 3,
      Summable (correctionSectorRow B typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow B (fun i : Fin 0 => i.elim0) κ ρ s z) < x)
    (typ : Fin m → Fin 3) :
    let J := Σ l : Fin (m+1), Fin l.val → Fin 3
    let total := ∑ u : J, ∑' z, correctionSectorRow B u.2 κ ρ s z
    let ordinary := ∑' z, correctionSectorRow B (fun i : Fin 0 => i.elim0) κ ρ s z
    let marked := ∑' z, correctionSectorRow B typ κ ρ s z
    let t := min 1 ((x-ordinary)/(1+total))
    let mass (z : (Σ k, CorrectionPositiveWord k m) × OrderedFieldRoot) :=
      vacuumPlanarCorrectionSectorRoot g B typ κ (ρ/4) s z.1 z.2
    Summable mass ∧ (∑' z, mass z) ≤
      marked / 12 + (2 : ℝ)^m * t⁻¹^m * x / (2 * (1 - 2*(Ci/Cg)*x)) := by
  intro J total ordinary marked t mass
  have hs := G.scale_pos
  let row (k : ℕ) (z : CorrectionPositiveWord k m × OrderedFieldRoot) :=
    correctionRetainedWordWeight κ s z.1 * vacuumPlanarCorrectionRootEnvelope g B
      (List.ofFn fun j => (selectedPatchFourierCoord (z.1.2 j),typ j)) (k+2)
      (Prod.fst ∘ z.1.1.val) (Prod.snd ∘ z.1.1.val) z.2
  let weight (k : ℕ) := (ρ/4)^(k+2) * s^(((k+2 : ℕ) : ℝ)/2-2)
  let K := (2 : ℝ)^m * t⁻¹^m * x / (1 - 2*(Ci/Cg)*x)
  have hrow (k : ℕ) : Summable (row k) ∧ (∑' z, row k z) ≤
      (s^2 / (ρ*Real.sqrt s)^(k+2)) * (marked + (2 : ℝ)^(k+2)*K) := by
    obtain ⟨t',_,_,hEq,hS,hBound⟩ :=
      physicalT2_relativeRoots_mass_le_of_relativeSectors G hCi hCg hρ hτ hsmall B hB
        hSector hOrd typ k
    refine ⟨hS,hBound.trans_eq ?_⟩
    change t' = t at hEq
    rw [hEq]
    dsimp only [K]
    ring
  have hweight (k : ℕ) : weight k * (s^2 / (ρ*Real.sqrt s)^(k+2)) =
      (1/4 : ℝ)^(k+2) := by
    have he : weight k = ((ρ/4)*Real.sqrt s)^(k+2) / s^2 := by
      unfold weight
      rw [← initialOutgoingEngineering_eq _ hs, mul_pow]
      ring
    rw [he, div_mul_div_comm, mul_comm (s^2), mul_div_mul_right _ _ (pow_ne_zero _ hs.ne'),
      ← div_pow]
    congr 1
    field_simp
  refine (physicalT2_mass_from_degree_bounds row weight mass marked K hweight hrow ?_ ?_
    (fun k => by unfold weight; positivity)).imp id (fun h => h.trans_eq (by unfold K; rw [div_div, mul_comm (1 - 2*(Ci/Cg)*x)]))
  · intro k u
    unfold weight row
    apply mul_nonneg (by positivity)
    exact mul_nonneg (by unfold correctionRetainedWordWeight; positivity)
      (vacuumPlanar_rootEnvelope_nonneg ..)
  · intro k u i
    unfold weight row mass vacuumPlanarCorrectionSectorRoot
    exact (mul_assoc _ _ _).symm

end TiltedIsing.Impl.RG.Packet3
