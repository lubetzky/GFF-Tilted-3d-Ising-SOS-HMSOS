-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTorusChartWeight
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowPinned
import Mathlib.Tactic

/-! # Restrict the absolute history reserve before native alternation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The unrestricted absolute pinned word mass of one actual native field history. -/
@[expose] noncomputable def uvSectionNativeHistoryAbsolutePinnedMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k n : ℕ} (i : Fin (n+2)) (h : UVNativeFieldHistory T k) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
    ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r h (fun j => (z j).1) (fun j => (z j).2)‖
    else 0)

private theorem uvSectionNativeNoneLength_largeOwner
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (root : HexCoord) {k d : ℕ}
    (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k)
    (hNone : uvSectionFieldLength F hT root σ h = none) :
    ∃ l : Fin (k+1), F.cstar * (T.scale : ℝ) ≤ vacuumTorusInputSize (h.val.1 l) := by
  obtain ⟨l, P, hp, hsized⟩ := uvSectionExceptional_none_imp_largeOwner F hT root σ h hNone
  have hp' : h.val.1 l = .inl P := hp
  refine ⟨l, ?_⟩
  rw [hp']
  simpa [vacuumTorusInputSize] using hsized

/-- The actual omitted `none`-length rows have an exceptional chart budget. The absolute reserve
is over every native history at order `k`; the omission filter is applied only after that reserve
is stated, before the signed first-site pin. -/
theorem uvSectionNativeOmission_exceptionalPinnedBudget_of_absoluteReserve
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (κ s Hs η a : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hHs : 0 < Hs) (hShape : F.shapeConstant ≤ Hs) (hTShape : rgTorusShapeNorm T ≤ Hs)
    (hη : 0 < η) (ha : 0 ≤ a) (hκa : κ * Real.sqrt (48 * Hs ^ 2) ≤ a / 2)
    {sMax : ℝ} (hsMax : s ≤ sMax)
    (hscale : (a / 2) ^ 2 * sMax * Hs /
      (4 * ((η / 2) * F.cstar) ^ 2) ≤ (T.scale : ℝ))
    (root : HexCoord)
    {k n : ℕ} (U V : Finset (UVNativeFieldEndpoint T))
    (i : Fin (n+2))
    (B : ℝ) (hB : 0 ≤ B)
    (mass : UVNativeFieldHistory T k → ℝ≥0∞)
    (hMass : ∀ h, mass h = uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i h)
    (hReserve : (∑' h : UVNativeFieldHistory T k,
      (∏ l : Fin (k+1), ENNReal.ofReal
        (Real.exp (η * vacuumTorusInputSize (h.val.1 l)))) * mass h) ≤ ENNReal.ofReal B) :
    (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
      uvChartWordWeight Γ[T] κ s z *
        ‖uvSectionNativeOmissionExceptionalRow F β ξ hT G S O ix cut r root
          (k := k) n U V i z‖ else 0) ≤
      Real.exp (-(η / 2) * (F.cstar * (T.scale : ℝ))) * B := by
  classical
  let Hf := UVNativeFieldHistory T k
  let row (h : Hf) (z : Fin (n+2) → JetLeg × Q[T]) :=
    uvNativeFieldHistoryRow F β ξ hT G S O ix cut r h (fun j => (z j).1) (fun j => (z j).2)
  let exc (h : Hf) := uvSectionNativeOmissionSelectedRow U V h ∧
    n+2 = physicalT3OuterEmittedDegree h.val ∧
      uvSectionFieldLength F hT root (Equiv.swap i 0) h = none
  let chartExp := Real.exp (κ * Real.sqrt (s * (2 * Hs * (T.scale : ℝ))))
  let Hexc := {h : Hf // exc h}
  letI : Fintype Hf := by
    unfold Hf UVNativeFieldHistory PhysicalTorusOuterHistory
    infer_instance
  letI : Fintype Hexc := by
    unfold Hexc
    infer_instance
  have hrowChart (h : Hf) :
      (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z * ‖row h z‖) else 0) ≤
        ENNReal.ofReal chartExp * mass h := by
    have hReal :
        (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
          uvChartWordWeight Γ[T] κ s z * ‖row h z‖ else 0) ≤
        chartExp * (∑ z : Fin (n+2) → JetLeg × Q[T],
          if (z i).2 = 0 then ‖row h z‖ else 0) := by
      calc
        _ ≤ ∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
              chartExp * ‖row h z‖ else 0 := by
                refine Finset.sum_le_sum fun z _ => ?_
                by_cases hz : (z i).2 = 0
                · simp only [hz, if_true]
                  exact mul_le_mul_of_nonneg_right
                    (uvChartWordWeight_le_exp_torus hκ hs.le hs1 hTShape z)
                    (norm_nonneg _)
                · simp [hz]
        _ = chartExp * (∑ z : Fin (n+2) → JetLeg × Q[T],
              if (z i).2 = 0 then ‖row h z‖ else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_
                by_cases hz : (z i).2 = 0 <;> simp [hz]
    have hsumENN :
        (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
          ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z * ‖row h z‖) else 0) =
        ENNReal.ofReal (∑ z : Fin (n+2) → JetLeg × Q[T],
          if (z i).2 = 0 then uvChartWordWeight Γ[T] κ s z * ‖row h z‖ else 0) := by
      calc
        _ = ∑ z : Fin (n+2) → JetLeg × Q[T],
              ENNReal.ofReal (if (z i).2 = 0 then
                uvChartWordWeight Γ[T] κ s z * ‖row h z‖ else 0) := by
                apply Finset.sum_congr rfl
                intro z _
                split_ifs <;> simp
        _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun z _ => by
              by_cases hz : (z i).2 = 0
              · simpa [hz] using mul_nonneg
                  (uvChartWordWeight_nonneg _ hs.le z) (norm_nonneg (row h z))
              · simp [hz])).symm
    have hmassEq : ENNReal.ofReal chartExp * mass h =
        ENNReal.ofReal (chartExp *
          (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then ‖row h z‖ else 0)) := by
      rw [hMass h, uvSectionNativeHistoryAbsolutePinnedMass,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [hsumENN, hmassEq]
    exact ENNReal.ofReal_le_ofReal hReal
  let reserve (h : Hf) := ∏ l : Fin (k+1), ENNReal.ofReal
    (Real.exp (η * vacuumTorusInputSize (h.val.1 l)))
  have hReserveExc : (∑' h : Hexc, reserve h.val * mass h.val) ≤ ENNReal.ofReal B := by
    exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun h => reserve h * mass h)).trans (by simpa [reserve] using hReserve)
  have hlarge : ∀ h : Hexc, (none : Option ℝ) = none →
      ∃ l : Fin (k+1), F.cstar * (T.scale : ℝ) ≤ vacuumTorusInputSize (h.val.val.1 l) := by
    intro h _
    exact uvSectionNativeNoneLength_largeOwner F hT root (Equiv.swap i 0)
      h.val h.property.2.2
  have hexMassAux := uvSectionExceptionalTupleMass_tsum_le_of_sizeReserve
    (T := T) (τ := F.cstar) (A := Hexc) (arity := fun _ => k+1)
    (primitive := fun h l => h.val.val.1 l) (len := fun _ => none)
    (mass := fun h => mass h.val) hη.le (ENNReal.ofReal B) hlarge hReserveExc
  let Hnone := {h : Hexc // (fun _ : Hexc => (none : Option ℝ)) h = none}
  let incl (h : Hexc) : Hnone := ⟨h, rfl⟩
  have hincl : Function.Injective incl := by
    intro h₁ h₂ heq
    exact congrArg Subtype.val heq
  have hexMass' : (∑' h : Hexc, mass h.val) ≤
      ENNReal.ofReal (Real.exp (-η * (F.cstar * (T.scale : ℝ)))) * ENNReal.ofReal B := by
    exact (ENNReal.tsum_comp_le_tsum_of_injective hincl (fun h => mass h.val)).trans hexMassAux
  have hfamily :
      (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z *
          ‖∑ h : {h : Hf // exc h}, row h.val z‖) else 0) ≤
      ENNReal.ofReal chartExp * (∑' h : {h : Hf // exc h}, mass h.val) := by
    let g (z : Fin (n+2) → JetLeg × Q[T]) (h : Hexc) :=
      if (z i).2 = 0 then ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z * ‖row h.val z‖) else 0
    let b (h : Hexc) := ENNReal.ofReal chartExp * mass h.val
    let f (z : Fin (n+2) → JetLeg × Q[T]) := if (z i).2 = 0 then
      ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z * ‖∑ h : Hexc, row h.val z‖) else 0
    have hpt : ∀ z, f z ≤ 1 * ∑' h : Hexc, g z h := by
      intro z
      by_cases hz : (z i).2 = 0
      · have hweighted : ENNReal.ofReal
            (uvChartWordWeight Γ[T] κ s z * ‖∑ h : Hexc, row h.val z‖) ≤
          ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z * ∑ h : Hexc, ‖row h.val z‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (norm_sum_le Finset.univ (fun h : Hexc => row h.val z))
            (uvChartWordWeight_nonneg _ hs.le z))
        have hsum : ENNReal.ofReal
            (uvChartWordWeight Γ[T] κ s z * ∑ h : Hexc, ‖row h.val z‖) =
            ∑' h : Hexc, g z h := by
          rw [ENNReal.ofReal_mul (uvChartWordWeight_nonneg _ hs.le z)]
          rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => norm_nonneg (row h.val z))]
          rw [tsum_fintype]
          simp only [g, if_pos hz]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← ENNReal.ofReal_mul (uvChartWordWeight_nonneg _ hs.le z)]
        simp only [f, if_pos hz, one_mul]
        exact hweighted.trans (le_of_eq hsum)
      · simp [f, hz]
    have hj : ∀ h : Hexc, ∑ z, g z h ≤ b h := by
      intro h
      change (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z * ‖row h.val z‖) else 0) ≤
        ENNReal.ofReal chartExp * mass h.val
      exact hrowChart h.val
    have hswap := uv_pinned_sum_swap (E := (1 : ℝ≥0∞))
      (g := g) (b := b) (f := f) hpt hj
    calc
      _ = ∑ z, f z := by rfl
      _ ≤ 1 * ∑' h : Hexc, b h := hswap
      _ = ENNReal.ofReal chartExp * (∑' h : Hexc, mass h.val) := by
        rw [one_mul, ENNReal.tsum_mul_left]
  have hsumEq :
      uvSectionNativeOmissionExceptionalRow F β ξ hT G S O ix cut r root
        (k := k) n U V i = fun z => ∑ h : {h : Hf // exc h}, row h.val z := by
    funext z
    unfold uvSectionNativeOmissionExceptionalRow
    change (∑ h : Hf, if uvSectionNativeOmissionSelectedRow U V h ∧
          uvSectionNativeOmissionLength F hT root i h = none then row h z else 0) =
        ∑ h : Hexc, row h.val z
    calc
      _ = ∑ h : Hf, if exc h then row h z else 0 := by
        apply Finset.sum_congr rfl
        intro h _
        by_cases hd : n+2 = physicalT3OuterEmittedDegree h.val
        · simp [exc, uvSectionNativeOmissionLength, hd]
        · have hz : row h z = 0 := by
            apply uvNativeFieldHistoryRow_eq_zero_of_ne F β ξ hT G S O ix cut r h
            intro he
            exact hd he
          simp [exc, uvSectionNativeOmissionLength, hd, hz]
      _ = ∑ h ∈ Finset.univ.filter exc, row h z := by
        simp only [Finset.sum_filter]
      _ = ∑ h : Hexc, row h.val z := by
        exact Finset.sum_subtype (p := exc) (Finset.univ.filter exc)
          (by
            intro h
            constructor
            · intro hh
              exact (Finset.mem_filter.mp hh).2
            · intro he
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
          (fun h : Hf => row h z)
  have habsorb := uvSectionExceptional_chartExponent_le_of_oversizeReserve F hT
    hShape hHs hs.le hsMax hη hκ hκa ha hscale
  have hfinal : ENNReal.ofReal chartExp *
      (ENNReal.ofReal (Real.exp (-η * (F.cstar * (T.scale : ℝ)))) * ENNReal.ofReal B) ≤
      ENNReal.ofReal (Real.exp (-(η/2) * (F.cstar * (T.scale : ℝ))) * B) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (chartExp * Real.exp (-η * (F.cstar * (T.scale : ℝ)))) * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa [chartExp] using habsorb) hB
  have hRealNonneg : 0 ≤ Real.exp (-(η/2) * (F.cstar * (T.scale : ℝ))) * B :=
    mul_nonneg (Real.exp_nonneg _) hB
  have hconv : ENNReal.ofReal
      (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        uvChartWordWeight Γ[T] κ s z * ‖∑ h : {h : Hf // exc h}, row h.val z‖ else 0) =
      (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        ENNReal.ofReal (uvChartWordWeight Γ[T] κ s z *
          ‖∑ h : {h : Hf // exc h}, row h.val z‖) else 0) := by
    calc
      _ = ∑ z : Fin (n+2) → JetLeg × Q[T],
            ENNReal.ofReal (if (z i).2 = 0 then
              uvChartWordWeight Γ[T] κ s z * ‖∑ h : {h : Hf // exc h}, row h.val z‖ else 0) :=
            ENNReal.ofReal_sum_of_nonneg (fun z _ => by
              by_cases hz : (z i).2 = 0
              · simpa [hz] using mul_nonneg
                  (uvChartWordWeight_nonneg _ hs.le z)
                  (norm_nonneg (∑ h : {h : Hf // exc h}, row h.val z))
              · simp [hz])
      _ = _ := by
              apply Finset.sum_congr rfl
              intro z _
              split_ifs <;> simp
  have hsumCap : ENNReal.ofReal chartExp * (∑' h : Hexc, mass h.val) ≤
      ENNReal.ofReal chartExp *
        (ENNReal.ofReal (Real.exp (-η * (F.cstar * (T.scale : ℝ)))) * ENNReal.ofReal B) :=
    mul_le_mul' (le_rfl : ENNReal.ofReal chartExp ≤ ENNReal.ofReal chartExp) hexMass'
  have hENN : ENNReal.ofReal
      (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        uvChartWordWeight Γ[T] κ s z * ‖∑ h : {h : Hf // exc h}, row h.val z‖ else 0) ≤
      ENNReal.ofReal (Real.exp (-(η/2) * (F.cstar * (T.scale : ℝ))) * B) := by
    rw [hconv]
    exact le_trans hfamily (le_trans hsumCap hfinal)
  have hRealBound := (ENNReal.ofReal_le_ofReal_iff hRealNonneg).mp hENN
  rw [hsumEq]
  exact hRealBound

end TiltedIsing.Impl.RG.Packet3
