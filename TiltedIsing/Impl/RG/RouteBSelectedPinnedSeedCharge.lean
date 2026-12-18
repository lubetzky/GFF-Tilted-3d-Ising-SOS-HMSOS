-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
import TiltedIsing.Impl.RG.RouteBSelectedBareLabeledCharge
import TiltedIsing.Impl.RG.ReferenceTerminalTailClause
import TiltedIsing.Impl.Reference.NativeUVInputC3TopPinnedReadout
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopBareWinding

/-! # Charge reversal of the pinned Route B UV measures -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference

private theorem fullCoefficient_reverseCharge {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation)
    (M : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (α : Fin u.card → Bool × Bool) :
    let full β := nativeUVC3TopFullCoefficient (r := r) L hL v top 0 M χ β j
    full α = (-1 : ℂ)^q • full (fun i => ((α i).1, !(α i).2)) := by
  intro full
  let β (i : Fin u.card) := ((α i).1, !(α i).2)
  letI : IsFiniteMeasure (full α).variation :=
    topFullCoefficient_finiteVariation L hL v hv top 0 M χ α j
  letI : IsFiniteMeasure (full β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top 0 M χ β j
  letI : IsFiniteMeasure (((-1 : ℂ)^q) • full β).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  apply referenceUV_torusLiftKernel_ext_of_retainedFourierTests L hL (M+1) α
  · exact nativeUVC3TopFullCoefficient_ae_central L hL v hv χ α top 0 M j
  · rw [VectorMeasure.variation_smul]
    exact (nativeUVC3TopFullCoefficient_ae_central L hL v hv χ β top 0 M j).filter_mono
      (Measure.ae_le_iff_absolutelyContinuous.mpr Measure.smul_absolutelyContinuous)
  intro N hN p l T
  have hp (i : Fin u.card) (b : Bool) (y : ℝ × ℝ) :
      referenceDensityTorusRawFourierPhase L (referenceDensityRetainedReversal L hL N (p i)).val
        (if !b then y else -y) =
      referenceDensityTorusRawFourierPhase L (p i).val (if b then y else -y) := by
    unfold referenceDensityTorusRawFourierPhase referenceDensityShellMomentum
    simp only [referenceDensityRetainedReversal, referenceDensityPhysicalModeMomentum_reversal,
      Prod.fst_neg, Prod.snd_neg]
    cases b <;> simp <;> ring
  have h := routeB_bareFullCoefficient_reverseLabeledFourierCharge (r := r)
    L hL top 0 M N (by positivity) hN v hv χ l u j α p
  let T' (y : (Fin u.card ⊕ Fin q) → ℝ × ℝ) :=
    (∏ a, referenceUV_sourceFourierTest L (l a) (y (.inr a))) *
        ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase L
          (referenceDensityRetainedReversal L hL N (p i)).val
          (if (β i).2 then y (.inl i) else -y (.inl i)))
  have hPair : T' = T := by
    funext y
    simp only [T', T, β, hp]
  change (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; full α]) =
    (-1 : ℂ)^q * ∫ᵛ y, T' y ∂[ContinuousLinearMap.mul ℝ ℂ; full β] at h
  rw [hPair] at h
  have hScale : (-1 : ℂ)^q • full β = ((-1 : ℝ)^q) • full β := by
    rw [← IsScalarTower.algebraMap_smul ℂ ((-1 : ℝ)^q)]
    simp
  change (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; full α]) =
    ∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; (-1 : ℂ)^q • full β]
  rw [hScale, VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  exact h

/-- Simultaneous field-charge reversal multiplies the pinned C.3 coefficient
measure by one minus sign per source. The full-cell identity determines its
measure before the same signed reanchoring is applied to both sides. -/
theorem routeB_barePinnedCoefficient_reverseCharge {r q f : ℕ}
    [Nonempty (Fin (r+q))] (w R : ℝ) (hw : 0 < w) (hR : 0 < R) (hR₁ : 1 ≤ R)
    (top : NativeUVC3TopDilation) (M : ℕ) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    let L := w * R
    let hL := mul_pos hw hR
    letI : Fact (0 < L) := ⟨hL⟩
    nativeUVC3TopCoefficient L w hL hw top 0 M r χ α j =
      (-1 : ℂ)^q • nativeUVC3TopCoefficient L w hL hw top 0 M r χ
        (fun i => ((α i).1, !(α i).2)) j := by
  intro L hL
  let : Fact (0 < L) := ⟨hL⟩
  let v := nativeUVTorusPotential L w hL hw
  obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hv : Continuous v := by
    change Continuous (nativeUVTorusPotential (w * R) w (mul_pos hw hR) hw)
    rw [nativePotential_eq_widthTorus w R hw hR]
    let : Fact (0 < R) := ⟨hR⟩
    exact (hpot R hR hR₁).continuous
  let u := Finset.univ.map (Fin.castLEEmb (by omega : f ≤ 2*f))
  have hu : u.card = f := by simp [u]
  have h := fullCoefficient_reverseCharge (r := r) L hL top M v hv χ u
  simp only at h
  rw [hu] at h
  let β (i : Fin f) := ((α i).1, !(α i).2)
  have hα := nativeUVC3TopFullCoefficient_wrapped_eq_pinned (r := r)
    L hL v hv χ α top 0 M j j
  have hβ := nativeUVC3TopFullCoefficient_wrapped_eq_pinned (r := r)
    L hL v hv χ β top 0 M j j
  rw [h j α, referenceUV_wrappedCoefficientReanchor_smul, hβ, smul_comm] at hα
  exact (smul_right_injective _ (pow_ne_zero 2 (by exact_mod_cast hL.ne' : (L : ℂ) ≠ 0))) hα.symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- The signed charge reversal survives the UV-first passage on the pinned
UV family used to initialize the restored receiver. -/
theorem RouteBReferenceOrders.PinnedViaUV.reverseCharge
    {D : AdaptedInfraredCutoffData} {V : RouteBReferenceOrders} (hV : V.PinnedViaUV D)
    {f m : ℕ} (hf : 2 ≤ f) (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (r : ℕ)
    (hr : 0 < r + m) :
    V f m hf χ α r = (-1 : ℂ)^m • V f m hf χ
      (fun i => ((α i).1, !(α i).2)) r := by
  let : Nonempty (Fin (r+m)) := ⟨⟨0, hr⟩⟩
  let β (i : Fin f) := ((α i).1, !(α i).2)
  ext E hE
  rw [smul_apply, smul_eq_mul]
  have hα := (hV f m hf χ α r).2 E
  have hβ := (hV f m hf χ β r).2 E
  refine tendsto_nhds_unique hα.2 ((hβ.2.const_mul ((-1 : ℂ)^m)).congr' ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ), packet9TorusSize_eventually D] with R hR hsize
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hLim := (hβ.1 R hsize).const_mul ((-1 : ℂ)^m)
  simp only [dite_eq_left hR₀] at hLim ⊢
  symm
  refine (hLim.congr (fun M => ?_)).limUnder_eq
  have h := routeB_barePinnedCoefficient_reverseCharge (r := r)
    (packet7InitialRadius D / 2) R (packet7C3PositionScale_pos D) hR₀ hR
    ⟨1, by norm_num⟩ M χ α (.inl ⟨0, by omega⟩)
  simpa only [smul_apply, smul_eq_mul] using
    (congrArg (fun W : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ => W E) h).symm

end TiltedIsing.Impl.RG.Packet3
