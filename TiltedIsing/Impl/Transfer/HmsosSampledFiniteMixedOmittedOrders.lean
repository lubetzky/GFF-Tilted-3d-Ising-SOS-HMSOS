-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarSuccessor
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep

/-! # Exact removal of over-degree planar inputs at each order -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- Restrict the complete incoming word before Wick contractions.
The output degree plays no role in this cutoff. -/
@[expose] def hmsosSampledShell_degreeRestrictedRaw (d : ℕ) (V : SourceRGRawKernel) :
    SourceRGRawKernel :=
  fun n a x => if n ≤ 2 * d then V n a x else 0

set_option backward.isDefEq.respectTransparency false in
/-- A planar datum is unchanged when every complete child fits the
grid. If any child is over degree the restricted contraction is zero,
even if its retained word fits the grid (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_rawColorContraction_degreeRestricted
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (m : ℕ) (K : Fin r → SourceRGRawKernel) :
    sourceRGRawColorContraction g r d (fun i => hmsosSampledShell_degreeRestrictedRaw m (K i)) =
      if ∀ i, d.degree i + 2 ≤ 2 * m then sourceRGRawColorContraction g r d K else 0 := by
  classical
  by_cases h : ∀ i, d.degree i + 2 ≤ 2 * m
  · rw [ite_eq_left h]
    have he : sourceRGRawMaskedInput d.family d.mask
        (fun i => hmsosSampledShell_degreeRestrictedRaw m (K i)) =
        sourceRGRawMaskedInput d.family d.mask K := by
      funext i a x
      unfold sourceRGRawMaskedInput hmsosSampledShell_degreeRestrictedRaw
      simp only [d.length i, ite_eq_left (h i)]
    unfold sourceRGRawColorContraction
    rw [he]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply sourceRGRawColorContraction_eq_zero_of_slot g d _ i
    intro a x
    simp only [hmsosSampledShell_degreeRestrictedRaw, d.length i, ite_eq_right hi]

private theorem sampledMixed_tsum_sub_indicator
    {X : Type*} (S : Set X) (f : X → ℂ) (h : Summable f) :
    (∑' i, f i) - (∑' i, S.indicator f i) = ∑' i : (Sᶜ : Set X), f i := by
  rw [← tsum_subtype]
  exact sub_eq_iff_eq_add'.mpr (h.tsum_subtype_add_tsum_subtype_compl S).symm

set_option backward.isDefEq.respectTransparency false in
/-- For an outgoing word in range, the omitted input-degree sum is
exactly the difference of the full and restricted planar connected
orders. At arity one only contracted data appear in this sum, since
the uncontracted word is in range (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_planarRawOrder_sub_degreeRestricted
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : SourceRGRawKernel) (m n : ℕ) (hn : n ≤ 2 * m)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (hSelf : Summable (fun d : JetKernelOneStepCanonicalSelfIndex =>
      sourceRGRawColorContraction g 1 d.datum (fun _ => V) n a x))
    (hBranch : ∀ r : ℕ, Summable (fun d : JetKernelOneStepColorDatum (r + 2) =>
      ((r + 2).factorial : ℂ)⁻¹ * sourceRGRawColorContraction g (r + 2) d (fun _ => V) n a x)) :
    ∀ r, hmsosSampledShell_planarRawOrder g V r n a x -
        hmsosSampledShell_planarRawOrder g (hmsosSampledShell_degreeRestrictedRaw m V) r n a x =
      match r with
      | 0 => ∑' d : {d : JetKernelOneStepCanonicalSelfIndex //
          ¬ ∀ i, d.datum.degree i + 2 ≤ 2 * m},
          sourceRGRawColorContraction g 1 d.val.datum (fun _ => V) n a x
      | r + 1 => ∑' d : {d : JetKernelOneStepColorDatum (r + 2) //
          ¬ ∀ i, d.degree i + 2 ≤ 2 * m},
          ((r + 2).factorial : ℂ)⁻¹ *
            sourceRGRawColorContraction g (r + 2) d.val (fun _ => V) n a x := by
  classical
  intro r
  cases r with
  | zero =>
    let S : Set JetKernelOneStepCanonicalSelfIndex := {d | ∀ i, d.datum.degree i + 2 ≤ 2 * m}
    let f (d : JetKernelOneStepCanonicalSelfIndex) :=
      sourceRGRawColorContraction g 1 d.datum (fun _ => V) n a x
    have he (d : JetKernelOneStepCanonicalSelfIndex) : sourceRGRawColorContraction g 1 d.datum
        (fun _ => hmsosSampledShell_degreeRestrictedRaw m V) n a x = S.indicator f d := by
      rw [hmsosSampledShell_rawColorContraction_degreeRestricted (K := fun _ => V)]
      by_cases hd : d ∈ S
      · rw [ite_eq_left (show ∀ i, d.datum.degree i + 2 ≤ 2 * m from hd), Set.indicator_of_mem hd]
      · rw [ite_eq_right (show ¬ ∀ i, d.datum.degree i + 2 ≤ 2 * m from hd), Set.indicator_of_notMem hd]
        rfl
    simp only [hmsosSampledShell_planarRawOrder, hmsosSampledShell_degreeRestrictedRaw, ite_eq_left hn,
      he, add_sub_add_left_eq_sub]
    exact sampledMixed_tsum_sub_indicator S f hSelf
  | succ r =>
    let S : Set (JetKernelOneStepColorDatum (r + 2)) := {d | ∀ i, d.degree i + 2 ≤ 2 * m}
    let f (d : JetKernelOneStepColorDatum (r + 2)) :=
      ((r + 2).factorial : ℂ)⁻¹ * sourceRGRawColorContraction g (r + 2) d (fun _ => V) n a x
    have he (d : JetKernelOneStepColorDatum (r + 2)) : ((r + 2).factorial : ℂ)⁻¹ *
        sourceRGRawColorContraction g (r + 2) d
          (fun _ => hmsosSampledShell_degreeRestrictedRaw m V) n a x = S.indicator f d := by
      rw [hmsosSampledShell_rawColorContraction_degreeRestricted (K := fun _ => V)]
      by_cases hd : d ∈ S
      · rw [ite_eq_left (show ∀ i, d.degree i + 2 ≤ 2 * m from hd), Set.indicator_of_mem hd]
      · rw [ite_eq_right (show ¬ ∀ i, d.degree i + 2 ≤ 2 * m from hd), Set.indicator_of_notMem hd]
        simp only [Pi.zero_apply, mul_zero]
    simp only [hmsosSampledShell_planarRawOrder, he]
    exact sampledMixed_tsum_sub_indicator S f (hBranch r)

end TiltedIsing.Impl.Transfer

end
