-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
public import TiltedIsing.Impl.Reference.C3WardUVScalarCharacter
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeWeight
import TiltedIsing.Impl.Reference.C3WardTestedCumulant

@[expose] public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
  TiltedIsing.Impl.Reference.TwoBlock
open GMT20Parameters
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

/-- The radial Gaussian Fourier transform is unchanged by reversing its
momentum. -/
private theorem packet8YGaussianFourier_even (v : GMT20NativePotential)
    (q : ℝ × ℝ) : v.fourier (-q) = v.fourier q := by
  unfold GMT20NativePotential.fourier
  rw [← integral_neg_eq_self (f := fun x : ℝ × ℝ =>
    (v.toFun x : ℂ) * Complex.exp (-Complex.I * (dot (-q) x : ℂ))) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hv : v.toFun (-x) = v.toFun x :=
    v.radial _ _ (by simp [planeNorm, Prod.fst_neg, Prod.snd_neg])
  have hdot : dot (-q) (-x) = dot q x := by
    simp [dot, Prod.fst_neg, Prod.snd_neg]
  dsimp only
  rw [hv, hdot]

/-- The Gaussian multiplier at `n` is the width-`s` transfer at the
opposite character used by the pinned readout. -/
theorem packet8YStep3_gaussianWidthTransfer
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (n : ℤ × ℤ) :
    let s := packet7InitialRadius D / 2
    let hs : 0 < s := by
      dsimp [s, packet7InitialRadius]
      exact div_pos (div_pos (mul_pos (by norm_num) D.shell.dStar.property)
        (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))) (by norm_num)
    packet7Gaussian.fourier
        (2 * Real.pi / L * (n.1 : ℝ), 2 * Real.pi / L * (n.2 : ℝ)) =
      gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian s hs) (s * L) (-n) := by
  intro s hs
  have hD := nativeUVC3_widthGaussian_transfer_dilate L s hL hs (-n)
  let q : ℝ × ℝ :=
    (2 * Real.pi / L * (n.1 : ℝ), 2 * Real.pi / L * (n.2 : ℝ))
  have hq : ((2 * Real.pi / L : ℝ) • (((-n).1 : ℝ), ((-n).2 : ℝ))) = -q := by
    ext <;> simp [q]
  have hUnit :
      gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian 1 zero_lt_one) L (-n) =
        packet7Gaussian.fourier q := by
    change packet7Gaussian.fourier
      ((2 * Real.pi / L : ℝ) • (((-n).1 : ℝ), ((-n).2 : ℝ))) = _
    rw [hq]
    exact packet8YGaussianFourier_even packet7Gaussian q
  change packet7Gaussian.fourier q =
    gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian s hs) (s * L) (-n)
  calc
    packet7Gaussian.fourier q =
        gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian 1 zero_lt_one) L (-n) :=
      hUnit.symm
    _ = gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian s hs) (s * L) (-n) :=
      hD.symm

/-- The empty-coordinate readout for the opposite pair transfer
labels. It pins at `.inr 1`, restores `2! T²`, and leaves the Gaussian
transfer visible for the coefficient bridge. -/
theorem packet8YStep3_empty_pair_character
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (k : ℤ) (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2) * L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ z, (packet7C3Parameters G).uvCutoff L ((M : ℤ) + k + 1) z =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2) * L) top M z)
    (ω : Fin 2 → ℤˣ) (n : ℤ × ℤ) (r : ℕ)
    (hv : Continuous (nativeUVTorusPotential ((packet7InitialRadius G / 2) * L)
      (packet7InitialRadius G / 2)
      (mul_pos hs hL) hs))
    (hev : ∀ z, nativeUVTorusPotential ((packet7InitialRadius G / 2) * L)
      (packet7InitialRadius G / 2) (mul_pos hs hL) hs (-z) =
      nativeUVTorusPotential ((packet7InitialRadius G / 2) * L)
        (packet7InitialRadius G / 2) (mul_pos hs hL) hs z) :
    packet7C3WardUVOrder G g L ((M : ℤ) + k + 1) r ω
      (fun i z => if z = (if i.val = 0 then -n else n) then 1 else 0) ∅ =
      (((g / (packet7C3Parameters G).discriminant : ℂ)^r *
        ∏ i : Fin 2,
          ((packet7InitialRadius G / 2 : ℂ) * (L : ℂ)^2 /
            (((packet7C3Parameters G).sqrtDisc : ℂ) *
              (((packet7InitialRadius G / 2) * L : ℝ) : ℂ)^2 *
              packet7C3WardInitialDensity G g (ω i)))) *
        (2 : ℂ) * (((packet7InitialRadius G / 2) * L : ℝ) : ℂ)^2 *
        ((∫ᵛ y, referenceUV_densityPhase ((packet7InitialRadius G / 2) * L) (-n)
          (referenceUV_toSquareTorus ((packet7InitialRadius G / 2) * L) y)
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopSmoothed ((packet7InitialRadius G / 2) * L)
              (packet7InitialRadius G / 2) (mul_pos hs hL) hs top M r
              (fun i => decide (ω i = 1))]) /
          gmt20NativeUVTransfer
            (gmt20NativeUVWidthGaussian (packet7InitialRadius G / 2) hs)
            ((packet7InitialRadius G / 2) * L) (-n))) := by
  let p : Fin 2 → ℤ × ℤ := fun i => if i.val = 0 then -n else n
  let a : Fin 2 → (ℤ × ℤ) → ℂ := fun i z => if z = p i then 1 else 0
  have h := packet7C3WardUVOrder_empty_characterPair G g L hL k hs hk top M hM
    htop ω p r hv hev
  simpa [p, a] using h

/-- Pair-labelled bare cumulants transport through the canonical projection
at the index `k = N - j - 1`. The quartic and both tested densities
are transported before the Fourier mask calibration. -/
theorem packet8YStep2_transportPair
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (N : ℤ) (j : ℕ) (hj : 1 ≤ j)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ) ^ (N - (j : ℤ) - 1) ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2) * L)]
    (top : NativeUVC3TopDilation)
    (htop : ∀ z, (packet7C3Parameters G).uvCutoff L N z =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2) * L) top j z)
    (ω : Fin 2 → ℤˣ) (p : Fin 2 → ℤ × ℤ) (r : ℕ) :
    let k : ℤ := N - (j : ℤ) - 1
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N' : ℤ := (j : ℤ) + k + 1
    let T := s * L
    let hT := mul_pos hs hL
    let b := gmt20NativeUVRadius N'
    let c := packet7InitialRadius G
    let m := irDim b L
    let E := referenceDensityTorusFieldModeEquiv T hT (j + 1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk j)).trans E.toEmbedding
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top j
      (referenceDensityTorusDecode T hT (j + 1) i).2.val ≠ 0
    let J := ((phiGen.comp (gmt20NativeUVExternalGen m)).comp
      (packet7C3SignedFieldProjection e d)).comp (packet7C3FourierMask keep)
    let S i := ({p i} : Finset (ℤ × ℤ))
    let a i z := if z = p i then 1 else 0
    let U : Fin (r + 2) → Alg m := Fin.addCases
      (fun _ => gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N')
      (fun i => packet7C3WardTestedDensity G g L N' (ω i) (a i))
    let V : Fin (r + 2) → Algebra (Fintype.card
      (ReferenceDensityTorusFieldMode T hT (j + 1))) := Fin.addCases
      (fun _ => referenceDensityTorusInteraction T hT (j + 1) 1
        (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs)))
      (fun i => ∫ z : ReferenceUVSquareTorus T,
        packet7C3WardSpatialProfile T (S i) (a i) z •
          referenceUV_densityOnTorus T hT (j + 1) (decide (ω i = 1)) z)
    let A i := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity G g (ω i))
    let D := -nativeUVC3TopBandCovariance T hT top 0 j
    let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N')
    let E₀ := (gmt20NativeRestrictModes b c L).comp phiEmbed
    E₀ (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (U i)))) =
      ((g / (P.discriminant : ℂ))^r * ∏ i, A i) •
        E₀ (gaussianCovarianceJointCumulant D
          (fun i => referenceUV_externalSubstitution J (V i))) := by
  let k : ℤ := N - (j : ℤ) - 1
  have hindex : (j : ℤ) + k + 1 = N := by dsimp [k]; omega
  have htop' : ∀ z, (packet7C3Parameters G).uvCutoff L ((j : ℤ) + k + 1) z =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2) * L) top j z := by
    intro z
    rw [hindex]
    exact htop z
  let S : Fin 2 → Finset (ℤ × ℤ) := fun i => {p i}
  let a : Fin 2 → (ℤ × ℤ) → ℂ := fun i z => if z = p i then 1 else 0
  have ha : ∀ i z, z ∉ S i → a i z = 0 := by
    intro i z hz
    simp only [S, Finset.mem_singleton] at hz
    simp [a, hz]
  have h := packet7C3WardTestedCumulant_eq_transported (r := r) (q := 2)
    G g L hL k hs hk top j hj htop' ω S a ha
  simpa [S, a] using h

end TiltedIsing.Impl.RG.Weak51

end
