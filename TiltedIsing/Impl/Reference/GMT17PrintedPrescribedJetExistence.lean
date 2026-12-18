-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedQuadraticGerm
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedQuarticGerm
import Mathlib.Tactic

/-! # The reality conditions for prescribed printed jets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- For a printed successor represented by its finite raw receiving
kernel, existence of real jets is equivalent to the two reality
identities for its raw readout. The two conserving germs and the
horizontal derivative already exist on this kernel. -/
theorem printedJets_exists_iff_rawReadouts_real (D : InfraredShellData)
    {a : ℝ} {j : ℕ} {s : ShellHistory (j + 1)} {V : Action (j + 2)}
    (hV : Functional.Step a (j + 1) s V) (K : JetKernel chartCellFermi)
    {κ b t : ℝ} (hκ : 0 < κ) (hb : 0 < b) (ht : 0 < t) (hK : K.FiniteAt κ b t)
    (hform : ∀ (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))),
      K.lowForm (2 * d) (preparedParentCellProbe D q) =
        printedPreparedFibreFactor (2 * (d + 1)) *
          ∑ γ : Fin (2 * (d + 1)) → Fin 4, V d (preparedParentChargeProbe q γ)) :
    (∃ ell z : ℝ, Jets (j + 2) V ell z) ↔
      (K.localReadout t).quartic.im = 0 ∧
        ((K.localReadout t).slope 0 0 + (K.localReadout t).slope 0 1).re = 0 := by
  let X := K.localReadout t
  constructor
  · rintro ⟨ell, z, hjets⟩
    have hQ := printedQuartic_eq_cellReadout_of_chargeForm D hV K hκ.le hb ht hK (hform 1) hjets
    have hS := printedScalar_eq_cellReadout_of_chargeForm D hV K hκ hb ht hK (hform 0) hjets
    have hQ' : X.quartic = (ell : ℂ) / 2 := by
      change X.quartic / 2 = _ at hQ
      linear_combination 2 * hQ
    have hS' : X.slope 0 0 + X.slope 0 1 = (z : ℂ) * (2 * Complex.I) :=
      (div_eq_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero)).mp hS
    change X.quartic.im = 0 ∧ (X.slope 0 0 + X.slope 0 1).re = 0
    rw [hQ', hS']
    simp [Complex.mul_re, Complex.mul_im]
  · rintro ⟨hQ, hS⟩
    obtain ⟨F, hF, hF0⟩ := printedQuartic_germ_of_chargeForm D hV K hκ.le hb ht hK (hform 1)
    obtain ⟨G, hG, hG'⟩ := printedQuadratic_germ_of_chargeForm D hV K hκ hb ht hK (hform 0)
    let L := X.slope 0 0 + X.slope 0 1
    refine ⟨2 * X.quartic.re, L.im / 2, F, G, hF, hG, ?_, ?_⟩
    · rw [hF0, show K.symbol 3 id 0 = X.quartic from rfl]
      apply Complex.ext
      · simp [Complex.mul_re]
      · simpa [Complex.mul_im] using hQ
    · change HasDerivAt _ (L / 2) 0 at hG'
      convert hG' using 1
      apply Complex.ext
      · simp [Complex.mul_re, show L.re = 0 from hS]
      · simp [Complex.mul_im]

end TiltedIsing.Impl.Reference.GMT17Printed
