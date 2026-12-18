-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedOmittedOrders

/-! # Canonical planar terms with in-range inputs and the prescribed output degree -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- The bounded-degree planar branching order only uses canonical
data with every complete input in range and with the requested
retained degree. This is the index on which the signed retained
colour channels can be matched (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_planarRawBranchOrder_degreeRestricted
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : SourceRGRawKernel)
    (m r n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    hmsosSampledShell_planarRawOrder g (hmsosSampledShell_degreeRestrictedRaw m V)
        (r + 1) n α x =
      ∑' e : {e : JetKernelOneStepColorDatum (r + 2) //
        (∀ i, e.degree i + 2 ≤ 2 * m) ∧ e.external = n},
        ((r + 2).factorial : ℂ)⁻¹ * sourceRGRawColorContraction g (r + 2) e.val (fun _ => V) n α x := by
  classical
  let S : Set (JetKernelOneStepColorDatum (r + 2)) :=
    {e | (∀ i, e.degree i + 2 ≤ 2 * m) ∧ e.external = n}
  let f (e : JetKernelOneStepColorDatum (r + 2)) :=
    ((r + 2).factorial : ℂ)⁻¹ * sourceRGRawColorContraction g (r + 2) e (fun _ => V) n α x
  change (∑' e : JetKernelOneStepColorDatum (r + 2), ((r + 2).factorial : ℂ)⁻¹ *
    sourceRGRawColorContraction g (r + 2) e (fun _ => hmsosSampledShell_degreeRestrictedRaw m V) n α x) =
      ∑' e : S, f e.val
  rw [tsum_subtype]
  apply tsum_congr
  intro e
  rw [hmsosSampledShell_rawColorContraction_degreeRestricted]
  by_cases hi : ∀ i, e.degree i + 2 ≤ 2 * m
  · rw [ite_eq_left hi]
    by_cases he : e.external = n
    · exact (Set.indicator_of_mem (show e ∈ S from ⟨hi, he⟩) f).symm
    · have hz : sourceRGRawColorContraction g (r + 2) e (fun _ => V) n α x = 0 := by
        unfold sourceRGRawColorContraction sourceRGRawSector
        exact dite_eq_right (Ne.symm he)
      rw [Set.indicator_of_notMem (show e ∉ S from fun h => he h.2), hz, mul_zero]
  · rw [ite_eq_right hi, Set.indicator_of_notMem (show e ∉ S from fun h => hi h.1)]
    simp only [Pi.zero_apply, mul_zero]

/-- The unary order keeps the uncontracted word and the in-range
self-contractions at the prescribed retained degree. The carry
retains the complete incoming word (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_planarRawSelfOrder_degreeRestricted
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : SourceRGRawKernel)
    (m n : ℕ) (hn : n ≤ 2 * m) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    hmsosSampledShell_planarRawOrder g (hmsosSampledShell_degreeRestrictedRaw m V) 0 n α x =
      V n α x + ∑' e : {e : JetKernelOneStepCanonicalSelfIndex //
        (∀ i, e.datum.degree i + 2 ≤ 2 * m) ∧ e.datum.external = n},
        sourceRGRawColorContraction g 1 e.val.datum (fun _ => V) n α x := by
  classical
  let S : Set JetKernelOneStepCanonicalSelfIndex :=
    {e | (∀ i, e.datum.degree i + 2 ≤ 2 * m) ∧ e.datum.external = n}
  let f (e : JetKernelOneStepCanonicalSelfIndex) :=
    sourceRGRawColorContraction g 1 e.datum (fun _ => V) n α x
  change hmsosSampledShell_degreeRestrictedRaw m V n α x +
    (∑' e : JetKernelOneStepCanonicalSelfIndex, sourceRGRawColorContraction g 1 e.datum
      (fun _ => hmsosSampledShell_degreeRestrictedRaw m V) n α x) = V n α x + ∑' e : S, f e.val
  rw [show hmsosSampledShell_degreeRestrictedRaw m V n α x = V n α x from ite_eq_left hn, tsum_subtype]
  apply congrArg (V n α x + ·)
  apply tsum_congr
  intro e
  change sourceRGRawColorContraction g 1 e.datum
    (fun _ => hmsosSampledShell_degreeRestrictedRaw m V) n α x = _
  rw [hmsosSampledShell_rawColorContraction_degreeRestricted]
  by_cases hi : ∀ i, e.datum.degree i + 2 ≤ 2 * m
  · rw [ite_eq_left hi]
    by_cases he : e.datum.external = n
    · exact (Set.indicator_of_mem (show e ∈ S from ⟨hi, he⟩) f).symm
    · have hz : sourceRGRawColorContraction g 1 e.datum (fun _ => V) n α x = 0 := by
        unfold sourceRGRawColorContraction sourceRGRawSector
        exact dite_eq_right (Ne.symm he)
      rw [Set.indicator_of_notMem (show e ∉ S from fun h => he h.2), hz]
  · rw [ite_eq_right hi, Set.indicator_of_notMem (show e ∉ S from fun h => hi h.1)]
    rfl

end TiltedIsing.Impl.Transfer

end
