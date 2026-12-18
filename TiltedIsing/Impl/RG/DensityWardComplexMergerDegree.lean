-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardComplexMergerCutoff
public import TiltedIsing.Impl.RG.WardUVStemMeasuredIdentity
import all TiltedIsing.Impl.Reference.C3WardNormalizedCutoff
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout

/-! # The complex Ward cutoff prices from measured degree bounds -/

@[expose] public section

open Filter Metric MeasureTheory
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

noncomputable section

variable (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)

/-- Retained word at one activity order, with the field pin restored. -/
def complexPinnedWord (hL : 0 < L) (hs : 0 < packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) {m : ℕ} (ω : Fin m → ℤˣ)
    (S : Fin m → Finset (ℤ × ℤ)) (a : Fin m → (ℤ × ℤ) → ℂ)
    (r : ℕ) (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) : ℂ :=
  if hu : 0 < u.card then
    let s := packet7InitialRadius D / 2
    let T := s*L
    let P := packet7C3Parameters D
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let A i := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity D g (ω i))
    ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * (m.factorial : ℂ) *
      ∑ β, ∫ᵛ y, packet7C3WardRetainedTest (packet7InitialRadius D) L T d u β J y
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T
          (nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M r
            (fun i => decide (ω i = 1)) β (.inl ⟨0, hu⟩))]
  else 0

section Cutoff
variable (hL : 0 < L) (k : ℤ) (hs : 0 < packet7InitialRadius D / 2)
  (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
  [Fact (0 < (packet7InitialRadius D / 2)*L)]
  (hside : 1 ≤ (packet7InitialRadius D / 2)*L)
  (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
  (htop : ∀ n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
    nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)

include hk hside hM htop in
theorem order_eq_complexPinnedWord {m : ℕ} (ω : Fin m → ℤˣ)
    (S : Fin m → Finset (ℤ × ℤ)) (a : Fin m → (ℤ × ℤ) → ℂ)
    (ha : ∀ i p, p ∉ S i → a i p = 0)
    (r : ℕ) [Nonempty (Fin (r+m))]
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) (hu : u.Nonempty) :
    packet7C3WardUVOrder D g L ((M : ℤ)+k+1) r ω a u =
      complexPinnedWord D g L hL hs top M ω S a r u := by
  let s := packet7InitialRadius D / 2
  let T := s*L
  let hT := mul_pos hs hL
  let j : Fin u.card ⊕ Fin m := .inl ⟨0, Finset.card_pos.mpr hu⟩
  obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := H T hT hside
  have h := packet7C3WardUVOrder_eq_restoredPairings (r := r)
    D g L hL k hs hk top M hM htop ω S a ha u j hv.continuous hv.even
  rw [h, complexPinnedWord, dite_eq_left (Finset.card_pos.mpr hu)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun β _ => ?_)
  have he := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r)
    T hT s hs hv.continuous top 0 M (fun i => decide (ω i = 1)) β j
  simp only [Nat.cast_zero] at he
  rw [he]

variable (ω : Fin 2 → ℤˣ) (S : Fin 2 → Finset (ℤ × ℤ)) (a : Fin 2 → (ℤ × ℤ) → ℂ)
  (ha : ∀ i p, p ∉ S i → a i p = 0)
  (hVac : ∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ),
    scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian (x*g) L ((M : ℤ)+k+1)) ≠ 0)

include hk hside hM htop ha hVac in
theorem marks_hasSum_complexPinnedWord_of_vacuum
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) :
    let W := packet7C3WardUVWeight D g L ((M : ℤ)+k+1) (ω 0) (ω 1) (a 0) (a 1)
    (∀ i : Fin 2, HasSum (fun r => complexPinnedWord D g L hL hs top M
        (fun _ : Fin 1 => ω i) (fun _ => S i) (fun _ => a i) r u)
      ((basis _).coord u (if i = 0 then W.normalizedMarks.1 else W.normalizedMarks.2.1))) ∧
    HasSum (fun r => complexPinnedWord D g L hL hs top M ω S a r u)
      ((basis _).coord u W.normalizedMarks.2.2) := by
  intro W
  by_cases hu : u.Nonempty
  · let N : ℤ := (M : ℤ)+k+1
    have hW : scalarPart W.ordinary ≠ 0 := by
      have h := hVac 1 (by norm_num [mem_closedBall_zero_iff])
      rw [one_mul] at h
      exact h
    obtain ⟨h₁, h₂⟩ := packet7C3WardUVPartition_summable_of_vacuum D g L N ω a hVac
    constructor
    · intro i
      refine (wardUVWeight_single_coord_hasSum_of_summable D g L N ω a u hu i hW
        (h₁ i)).congr_fun fun r => ?_
      exact (order_eq_complexPinnedWord D g L hL k hs hk hside top M hM htop
        (fun _ : Fin 1 => ω i) (fun _ => S i) (fun _ => a i) (fun _ => ha i) r u hu).symm
    · have he : (basis _).coord u W.normalizedMarks.2.2 = (basis _).coord u W.mixedLog := by
        change (basis _).coord u (W.mixedLog - algebraMap ℂ _ (scalarPart W.mixedLog)) = _
        rw [map_sub, coord_algebraMap_of_nonempty hu, sub_zero]
      rw [he]
      refine (packet7C3WardUVWeight_mixedLog_hasSum_of_summable D g L N ω a hW h₁ h₂ u).congr_fun
        fun r => ?_
      exact (order_eq_complexPinnedWord D g L hL k hs hk hside top M hM htop ω S a ha r u hu).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hu]
    have hz (X : Field D L) :
        (basis _).coord ∅ (X - algebraMap ℂ _ (scalarPart X)) = 0 := by
      change scalarPart (X - algebraMap ℂ _ (scalarPart X)) = 0
      rw [map_sub, scalarPart_algebraMap, sub_self]
    constructor
    · intro i
      split <;> simp only [Packet7C3MarkedWeight.normalizedMarks, gmt20NativeLogInsertion,
        hz, complexPinnedWord, Finset.card_empty, lt_self_iff_false, dite_false] <;> exact hasSum_zero
    · simp only [Packet7C3MarkedWeight.normalizedMarks, hz, complexPinnedWord,
        Finset.card_empty, lt_self_iff_false, dite_false]
      exact hasSum_zero

include hk hside hM htop ha hVac in
/-- The mixed UV response at complex coupling sums the signed degree bounds
against the same ultraviolet mass as the singleton responses. -/
theorem complexWardStem_enorm_le_of_pinnedDegreeBounds
    (H : ℕ) (G Z B t : ℝ≥0∞) (W : ℕ → ℕ → ℕ → ℝ≥0∞)
    (hMass : referenceUV_uvJointMass G Z W ≤ B) :
    let E := complexWardStemLinear D g L H 0
    let C := complexPinnedWord D g L hL hs top M ω S a
    (∀ r f, ‖∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
      C r u * E (basis _ u)‖ₑ ≤ t * (G^r * Z^2 * W r 2 f)) →
    ‖complexWardStem D g L true H 0
      (packet7C3WardUVWeight D g L ((M : ℤ)+k+1) (ω 0) (ω 1) (a 0) (a 1)).normalizedMarks.2.2‖ₑ ≤
      t * B := by
  intro E C h
  rw [← complexWardStemLinear_apply]
  exact linear_enorm_le_of_degree_bounds G Z B W hMass E _ C
    (fun u => (marks_hasSum_complexPinnedWord_of_vacuum D g L hL k hs hk hside top M hM htop
      ω S a ha hVac u).2) 2 t h

include hk hside hM htop ha hVac in
/-- A bilinear degree price bounds both kinds of complex cutoff merger.
The input columns are the two actual signed singleton marks. -/
theorem complexWardMerger_enorm_le_of_pinnedDegreeBounds
    (j : ℕ) (n : Option ℕ) (G Z B t : ℝ≥0∞) (W : ℕ → ℕ → ℕ → ℝ≥0∞)
    (hMass : referenceUV_uvJointMass G Z W ≤ B) :
    let E := complexWardMerger D g L j n
    let C i := complexPinnedWord D g L hL hs top M (fun _ : Fin 1 => ω i) (fun _ => S i) (fun _ => a i)
    let U := (packet7C3WardUVWeight D g L ((M : ℤ)+k+1) (ω 0) (ω 1) (a 0) (a 1)).normalizedMarks
    (∀ r f s d, ‖∑ v : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with v.card = d,
      C 1 s v * ∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
        C 0 r u * E (basis _ u) (basis _ v)‖ₑ ≤
          (t * (G^r * Z^1 * W r 1 f)) * (G^s * Z^1 * W s 1 d)) →
    ‖E U.1 U.2.1‖ₑ ≤ t * B * B := by
  intro E C U h
  have hRows u := (marks_hasSum_complexPinnedWord_of_vacuum D g L hL k hs hk hside top M hM htop
    ω S a ha hVac u).1
  refine pair_enorm_le_of_degree_bounds G Z B W hMass E U.1 U.2.1 (C 0) (C 1) ?_ ?_ t h
  · intro u
    simpa only [eq_self, ite_true] using hRows u 0
  · intro u
    simpa only [one_ne_zero, ite_false] using hRows u 1

end Cutoff

end
end TiltedIsing.Impl.RG.Weak51.WardMerger
