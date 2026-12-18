-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYStep1FormalLogIdentity
public import TiltedIsing.Impl.RG.GaussianUVYStep1MarkedReadouts
public import TiltedIsing.Impl.RG.FiniteWindowJointAnalytic
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open GMT20Parameters
open scoped BigOperators

private theorem formalLogComp_second {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (p : FormalMultilinearSeries ℂ E ℂ) (v : Fin 2 → E) :
    ((FormalMultilinearSeries.ofScalars ℂ
      (fun n : ℕ => -(-1 : ℂ) ^ n / n)).comp p) 2 v =
      p 2 v - (2 : ℂ)⁻¹ * ((p 1 (fun _ => v 0)) * (p 1 (fun _ => v 1))) := by
  classical
  let c₁ : Composition 2 := Composition.single 2 (by omega)
  let c₂ : Composition 2 := Composition.ones 2
  have hne : c₁ ≠ c₂ := by
    intro h
    have hb := congrArg Composition.blocks h
    simp [c₁, c₂, Composition.single_blocks, Composition.ones_blocks] at hb
  have henum : ({c₁, c₂} : Finset (Composition 2)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      simp
    · simpa [Finset.card_univ, composition_card, hne]
  rw [FormalMultilinearSeries.comp]
  rw [← henum, Finset.sum_pair hne]
  dsimp [FormalMultilinearSeries.compAlongComposition,
    FormalMultilinearSeries.ofScalars]
  norm_num [c₁, c₂, Composition.single_length, Composition.ones_length]
  simp [c₁, c₂, FormalMultilinearSeries.applyComposition_single,
    FormalMultilinearSeries.applyComposition_ones,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, Fin.cast, Fin.castLE]
  ring

theorem packet8UVFiniteLogRatio_mixedDerivative_mul_sq
    {f : (Fin 2 → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 ≠ 0) :
    (f 0) ^ 2 * gmt20MixedDerivative (fun t => Complex.log (f t / f 0)) =
      f 0 * gmt20MixedDerivative f -
        (fderiv ℂ f 0 (Pi.single 0 (1 : ℂ))) *
          (fderiv ℂ f 0 (Pi.single 1 (1 : ℂ))) := by
  classical
  let c := f 0
  let g : (Fin 2 → ℂ) → ℂ := fun t => c⁻¹ • f t
  have hg : AnalyticAt ℂ g 0 := by
    change AnalyticAt ℂ (c⁻¹ • f) 0
    exact hf.const_smul
  have hg0 : g 0 = 1 := by
    dsimp [g, c]
    simp [smul_eq_mul, inv_mul_cancel₀ h0]
  obtain ⟨pF, hpF⟩ := hf
  let p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ := c⁻¹ • pF
  have hp : HasFPowerSeriesAt g p 0 := by
    change HasFPowerSeriesAt (c⁻¹ • f) (c⁻¹ • pF) 0
    exact hpF.const_smul
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ => -(-1 : ℂ) ^ n / n)
  have hq : HasFPowerSeriesAt Complex.log q 1 := by
    simpa [q] using hasFPowerSeriesAt_clog_one
  rw [← hg0] at hq
  have hlog := hq.comp hp
  obtain ⟨ρ, hball⟩ := hlog
  let v : Fin 2 → (Fin 2 → ℂ) := fun i => Pi.single i (1 : ℂ)
  have hlogDeriv := hball.iteratedFDeriv_eq_sum_of_completeSpace v
  have hnePerm : Equiv.refl (Fin 2) ≠ Equiv.swap (0 : Fin 2) 1 := by
    intro h
    have h0 := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h
    norm_num [Equiv.swap_apply_def] at h0
  have hperm : ({(Equiv.refl (Fin 2)), Equiv.swap (0 : Fin 2) 1} :
      Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le
    · intro σ hσ
      simp
    · simpa [Finset.card_univ, Fintype.card_perm, Finset.card_pair, hnePerm]
  have hgBall : ∃ ρg, HasFPowerSeriesOnBall g p 0 ρg := hp
  obtain ⟨ρg, hgb⟩ := hgBall
  obtain ⟨ρf, hfb⟩ := hpF
  have hgDeriv := hgb.iteratedFDeriv_eq_sum_of_completeSpace v
  have hfDeriv := hfb.iteratedFDeriv_eq_sum_of_completeSpace v
  have hfmix : gmt20MixedDerivative f =
      (pF 2) v + (pF 2) (fun i => v (Equiv.swap (0 : Fin 2) 1 i)) := by
    change (iteratedFDeriv ℂ 2 f 0) v = _
    rw [hfDeriv, ← hperm, Finset.sum_pair hnePerm]
    simp [v, Equiv.swap_apply_def, Function.comp_apply]
  have hgmix : gmt20MixedDerivative g =
      (p 2) v + (p 2) (fun i => v (Equiv.swap (0 : Fin 2) 1 i)) := by
    change (iteratedFDeriv ℂ 2 g 0) v = _
    rw [hgDeriv, ← hperm, Finset.sum_pair hnePerm]
    simp [v, Equiv.swap_apply_def, Function.comp_apply]
  have hp1 (w : Fin 2 → ℂ) :
      p 1 (fun _ : Fin 1 => w) = fderiv ℂ g 0 w := by
    have h := hgb.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin 1 => w)
    simpa [iteratedFDeriv_one_apply] using h.symm
  have hpF1 (w : Fin 2 → ℂ) :
      pF 1 (fun _ : Fin 1 => w) = fderiv ℂ f 0 w := by
    have h := hfb.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin 1 => w)
    simpa [iteratedFDeriv_one_apply] using h.symm
  have hlogExpand :
      gmt20MixedDerivative (fun t => Complex.log (g t)) =
        gmt20MixedDerivative g -
          (fderiv ℂ g 0 (Pi.single 0 (1 : ℂ))) *
            (fderiv ℂ g 0 (Pi.single 1 (1 : ℂ))) := by
    change (iteratedFDeriv ℂ 2 (Complex.log ∘ g) 0) v = _
    rw [hgmix, hlogDeriv, ← hperm, Finset.sum_pair hnePerm]
    rw [formalLogComp_second, formalLogComp_second]
    simp [Equiv.refl_apply, Equiv.swap_apply_def, Function.comp_apply, v]
    rw [hp1 (Pi.single 0 (1 : ℂ)), hp1 (Pi.single 1 (1 : ℂ))]
    ring
  have hfirst0 : fderiv ℂ g 0 (Pi.single 0 (1 : ℂ)) =
      c⁻¹ * fderiv ℂ f 0 (Pi.single 0 (1 : ℂ)) := by
    rw [← hp1 (Pi.single 0 (1 : ℂ))]
    rw [show p 1 (fun _ : Fin 1 => Pi.single 0 (1 : ℂ)) =
      c⁻¹ * pF 1 (fun _ : Fin 1 => Pi.single 0 (1 : ℂ)) by simp [p, smul_eq_mul]]
    rw [← hpF1 (Pi.single 0 (1 : ℂ))]
  have hfirst1 : fderiv ℂ g 0 (Pi.single 1 (1 : ℂ)) =
      c⁻¹ * fderiv ℂ f 0 (Pi.single 1 (1 : ℂ)) := by
    rw [← hp1 (Pi.single 1 (1 : ℂ))]
    rw [show p 1 (fun _ : Fin 1 => Pi.single 1 (1 : ℂ)) =
      c⁻¹ * pF 1 (fun _ : Fin 1 => Pi.single 1 (1 : ℂ)) by simp [p, smul_eq_mul]]
    rw [← hpF1 (Pi.single 1 (1 : ℂ))]
  have hsecond : gmt20MixedDerivative g = c⁻¹ * gmt20MixedDerivative f := by
    rw [hgmix]
    rw [show (p 2) v = c⁻¹ * (pF 2) v by simp [p, smul_eq_mul],
      show (p 2) (fun i => v (Equiv.swap (0 : Fin 2) 1 i)) =
        c⁻¹ * (pF 2) (fun i => v (Equiv.swap (0 : Fin 2) 1 i)) by simp [p, smul_eq_mul],
      hfmix]
    ring
  calc
    (f 0) ^ 2 * gmt20MixedDerivative (fun t => Complex.log (f t / f 0)) =
        c ^ 2 * gmt20MixedDerivative (fun t => Complex.log (g t)) := by
          congr 2
          funext t
          change Complex.log (f t / f 0) = Complex.log ((f 0)⁻¹ * f t)
          congr 1
          rw [div_eq_mul_inv]
          rw [mul_comm]
    _ = c ^ 2 * (gmt20MixedDerivative g -
          (fderiv ℂ g 0 (Pi.single 0 (1 : ℂ))) *
            (fderiv ℂ g 0 (Pi.single 1 (1 : ℂ)))) := by rw [hlogExpand]
    _ = f 0 * gmt20MixedDerivative f -
          (fderiv ℂ f 0 (Pi.single 0 (1 : ℂ))) *
            (fderiv ℂ f 0 (Pi.single 1 (1 : ℂ))) := by
          rw [hsecond, hfirst0, hfirst1]
          dsimp [c]
          field_simp [h0]

theorem packet8UVFiniteLogRatio_readoutIdentity_of_nonzeroVacuum
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) (u : ℂ)
    (h0 : scalarPart (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian u J L N 0) ≠ 0) :
    let W := fun t : Fin 2 → ℂ => scalarPart (gmt20SignedUVWeight
      (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
      packet7Gaussian u J L N t)
    (W 0) ^ 2 * gmt20MixedDerivative (fun t => Complex.log (W t / W 0)) =
      packet8UVMarkedMomentReadout D L N J ∅ u *
          packet8UVMarkedMomentReadout D L N J {0, 1} u -
        packet8UVMarkedMomentReadout D L N J {0} u *
          packet8UVMarkedMomentReadout D L N J {1} u := by
  classical
  let W := fun t : Fin 2 → ℂ => scalarPart (gmt20SignedUVWeight
    (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
    packet7Gaussian u J L N t)
  have hcoords := FiniteWindow.gmt20SignedUVWeight_algCoordsAnalytic
    (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
    packet7Gaussian u J L N
  have hW : AnalyticAt ℂ W 0 := by
    change AnalyticAt ℂ (fun t : Fin 2 → ℂ =>
      (basis (irDim (packet7InitialRadius D) L)).coord ∅
        (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian u J L N t)) 0
    exact hcoords ∅
  have hidentity := packet8UVFiniteLogRatio_mixedDerivative_mul_sq hW h0
  rcases packet8UVFourMarkedReadouts_proved D L N J u with
    ⟨hbase, h0read, h1read, h01read⟩
  have hderiv0 : fderiv ℂ W 0 (Pi.single 0 (1 : ℂ)) =
      packet8UVMarkedMomentReadout D L N J {0} u := by
    simpa [iteratedFDeriv_one_apply] using h0read
  have hderiv1 : fderiv ℂ W 0 (Pi.single 1 (1 : ℂ)) =
      packet8UVMarkedMomentReadout D L N J {1} u := by
    simpa [iteratedFDeriv_one_apply] using h1read
  rw [h01read, hderiv0, hderiv1] at hidentity
  change (W 0) ^ 2 * gmt20MixedDerivative (fun t => Complex.log (W t / W 0)) =
    packet8UVMarkedMomentReadout D L N J ∅ u *
        packet8UVMarkedMomentReadout D L N J {0, 1} u -
      packet8UVMarkedMomentReadout D L N J {0} u *
        packet8UVMarkedMomentReadout D L N J {1} u
  calc
    _ = W 0 * packet8UVMarkedMomentReadout D L N J {0, 1} u -
        packet8UVMarkedMomentReadout D L N J {0} u *
          packet8UVMarkedMomentReadout D L N J {1} u := hidentity
    _ = packet8UVMarkedMomentReadout D L N J ∅ u *
        packet8UVMarkedMomentReadout D L N J {0, 1} u -
        packet8UVMarkedMomentReadout D L N J {0} u *
          packet8UVMarkedMomentReadout D L N J {1} u := by rw [← hbase]

end TiltedIsing.Impl.RG.Weak51

end
