-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistory
public import TiltedIsing.Impl.Reference.SelectedOrdinaryCumulantJet
import all TiltedIsing.Impl.RG.FiniteWindowFieldMajorant
import TiltedIsing.Impl.Reference.NativeUVInputC3Radius

/-! # The signed field conversion for the auxiliary-period seed -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem finiteWindow_seedVector_eq_scaledOccurrenceJet
    (c B s : ℝ) (hB : 0 < B) (hs : 0 < s) (a : ℂ) (β : Bool × Bool) (x : ℝ × ℝ) :
    nativeOrdinaryOccurrenceJet c B (s*B) a β [] (s • x) =
      (((s : ℂ)^2)⁻¹ * (if β.2 then -a⁻¹ else a⁻¹)) • packet9NativeFieldVector c B β x := by
  classical
  let χ : ℤˣ := if β.1 then 1 else -1
  let A : ℂ := if β.2 then -a⁻¹ else a⁻¹
  have hχ (v : ℤˣ) : decide (v = 1) = β.1 ↔ v = χ := by
    rcases β with ⟨b,d⟩
    cases b <;> rcases Int.units_eq_one_or v with hv | hv <;> simp [χ, hv]
  have hPhase (n : ℤ × ℤ) :
      referenceDensityTorusRawFourierPhase (s*B) n (if β.2 then (s • x) else -(s • x)) =
      (if β.2 then -Complex.I else Complex.I) * (dot (adaptedMode B n) x : ℂ) := by
    unfold referenceDensityTorusRawFourierPhase
    rw [show referenceDensityShellMomentum (s*B) n = adaptedMode (s*B) n from rfl,
      nativeUVC3_adaptedMode_dilate s B hs hB n]
    split_ifs <;>
      simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_neg,Prod.snd_neg,smul_eq_mul,dot] <;>
      push_cast <;>
      field_simp [hs.ne'] <;>
      ring
  unfold nativeOrdinaryOccurrenceJet packet9NativeFieldVector
  simp only [List.map_nil,List.prod_nil,mul_one,Fintype.sum_prod_type,hχ,hPhase]
  simp_rw [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [show (irModes c B).attach = Finset.univ by ext n; simp, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hβ : β.2 = true <;>
    simp only [hβ, Bool.false_eq_true, ite_true, ite_false, smul_smul, Complex.ofReal_mul, χ, mul_pow, mul_inv, inv_pow] <;>
    congr 1 <;>
    ring

/-- An auxiliary seed field at a physical position gives the native
zero-jet generator at the dilated position, with the inverse area and
the signed field conversion on the same chirality. -/
theorem finiteWindow_seedField_eq_scaledOccurrenceJet
    (c B s : ℝ) (hB : 0 < B) (hs : 0 < s) (a : ℂ) (β : Bool × Bool) (x : ℝ × ℝ) :
    ExteriorAlgebra.ι ℂ (nativeOrdinaryOccurrenceJet c B (s*B) a β [] (s • x)) =
      (((s : ℂ)^2)⁻¹ * (if β.2 then -a⁻¹ else a⁻¹)) • field c B β x := by
  rw [finiteWindow_seedVector_eq_scaledOccurrenceJet c B s hB hs, map_smul,
    packet9NativeField_eq_generator]

/-- The pointwise conversion preserves the full ordered auxiliary seed
word. The signed scalar on each fermion slot is multiplied once. -/
theorem finiteWindow_seedFieldWord_eq_scaledOccurrenceJets
    {f : ℕ} (c B s : ℝ) (hB : 0 < B) (hs : 0 < s) (a : ℂ)
    (β : Fin f → Bool × Bool) (x : Fin f → ℝ × ℝ) :
    ExteriorAlgebra.ιMulti ℂ f
      (fun i => nativeOrdinaryOccurrenceJet c B (s*B) a (β i) [] (s • x i)) =
      (∏ i, ((s : ℂ)^2)⁻¹ * (if (β i).2 then -a⁻¹ else a⁻¹)) •
        (List.ofFn fun i => field c B (β i) (x i)).prod := by
  classical
  simp only [finiteWindow_seedVector_eq_scaledOccurrenceJet c B s hB hs,
    AlternatingMap.map_smul_univ, packet9NativeField_eq_generator, ExteriorAlgebra.ιMulti_apply]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
