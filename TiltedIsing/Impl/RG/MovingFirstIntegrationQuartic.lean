-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationEndpointNorm
public import TiltedIsing.Impl.RG.RenormalizedTreePhysicalLocalization
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesAnchoredMoments
import TiltedIsing.Impl.RG.MovingFirstIntegrationEndpointContinuityHelper
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Moving quartic Fourier readout

Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. A support tree bounds the displacement
of each of the four fields from the anchor. Splitting the exponent
between the four fields gives a product of summable lattice envelopes.
-/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG
variable [LinearOrder FieldOccurrence]

private theorem summable_tuple_product {X : Type*} (f : X → ℝ) (hf : Summable f)
    (h₀ : ∀ x, 0 ≤ f x) (n : ℕ) :
    Summable fun x : Fin n → X => ∏ i, f (x i) := by
  induction n with
  | zero =>
    let : Subsingleton (Fin 0 → X) := ⟨fun x y => funext (fun i => Fin.elim0 i)⟩
    exact Summable.of_finite
  | succ n ih =>
    let g (x : Fin n → X) : ℝ := ∏ i, f (x i)
    have hg : Summable g := ih
    have hg₀ : 0 ≤ g := fun _ => Finset.prod_nonneg fun _ _ => h₀ _
    have h : Summable (fun x : X × (Fin n → X) => f x.1 * g x.2) :=
      @Summable.mul_of_nonneg X (Fin n → X) f g hf hg h₀ hg₀
    let e (x : Fin (n+1) → X) : X × (Fin n → X) := (x 0, fun i => x i.succ)
    have he : Function.Injective e := by
      intro x y hxy
      funext i
      refine Fin.cases (congrArg Prod.fst hxy) (fun j => ?_) i
      exact congrFun (congrArg Prod.snd hxy) j
    have hs := h.comp_injective he
    change Summable (fun x : Fin (n+1) → X => f (x 0) * ∏ i : Fin n, f (x i.succ)) at hs
    simpa only [Fin.prod_univ_succ] using hs

/-- The actual zero-relative-momentum quartic readout has a uniform
bound and is continuous for the moving Fermi phase. The constant
depends on the spatial and degree weights alone. -/
theorem movingFirstStep_quarticReadout_of_anchoredNorm
    (a c : {x : ℝ // 0 < x}) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type*} [TopologicalSpace Y]
      (K : Y → Finset FieldOccurrence → ℂ) (p : Y → Fin 2 → ℝ × ℝ)
      (hK : ∀ S, Continuous fun y => K y S) (hp : ∀ w, Continuous fun y => p y w)
      (b : ℝ) (hb : 0 ≤ b)
      (hbound : ∀ y, anchoredKernelNorm (K y) a c ≤ ENNReal.ofReal b),
      let t (y : Y) := ∑' x : RGAnchoredPositionTuple 3,
        initialEndpoint_fermiKernel (K y) (p y) 4 rgLocalQuarticLabels x.1
      Continuous t ∧ ∀ y, ‖t y‖ ≤ C * b := by
  let v (x : ℤ × ℤ) := momentumNorm ((x.1 : ℝ), (x.2 : ℝ))
  let f (x : ℤ × ℤ) := Real.exp (-(a.val/4) * Real.sqrt (v x))
  have hfpos x : 0 < f x := Real.exp_pos _
  obtain ⟨M, hM, hsum⟩ := infrared_exp_sqrt_lattice_sum (a.val/4) 1
    (by positivity [a.property]) zero_lt_one
  have hf : Summable f := by
    simpa only [f, v, one_pow, div_one, one_mul] using (hsum 1 zero_lt_one le_rfl).1
  let H (x : RGAnchoredPositionTuple 3) := ∏ i, f (x.val i)
  have hH : Summable H := (summable_tuple_product f hf (fun x => (hfpos x).le) 4).comp_injective
    Subtype.val_injective
  let C := (1 + ∑' x, H x) / c.val^4
  have hHnonneg x : 0 ≤ H x := Finset.prod_nonneg fun i _ => (hfpos (x.val i)).le
  have hTotal : 0 ≤ ∑' x, H x := tsum_nonneg hHnonneg
  refine ⟨C, by dsimp only [C]; positivity [c.property], ?_⟩
  intro Y _ K p hK hp b hb hbound
  dsimp only
  let G (x : RGAnchoredPositionTuple 3) := (b / c.val^4) * H x
  have hG : Summable G := hH.mul_left _
  have hdom (y : Y) (x : RGAnchoredPositionTuple 3) :
      ‖initialEndpoint_fermiKernel (K y) (p y) 4 rgLocalQuarticLabels x.val‖ ≤ G x := by
    let u := initialEndpoint_originalTuple rgLocalQuarticLabels x.val
    by_cases hu : Function.Injective u
    · let S := Finset.univ.image u
      let L := anchoredTreeLength S
      have hm (i : Fin 4) : u i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hspace (i : Fin 4) : Real.sqrt (v (x.val i)) ≤ L := by
        have hd := initialEndpoint_stretchedDistance_le_support S (u i) (u 0) (hm i) (hm 0)
        have he : ‖firstTreeOccurrencePosition (u i) - firstTreeOccurrencePosition (u 0)‖ =
            v (x.val i) := by
          simp [u, v, initialEndpoint_originalTuple, firstTreeOccurrencePosition, x.property,
            momentumNorm, Complex.norm_def, Complex.normSq_apply, pow_two]
        simpa only [initialEndpoint_stretchedDistance, he] using hd
      have hcount : S.card = 4 := by rw [Finset.card_image_of_injective _ hu, Finset.card_fin]
      have hw : ‖K y S‖ * c.val^4 * Real.exp (a.val * L) ≤ b := by
        apply (ENNReal.ofReal_le_ofReal_iff hb).mp
        rw [← hcount]
        apply le_trans ?_ (hbound y)
        unfold anchoredKernelNorm
        exact (le_iSup (fun j => ∑' A : Finset FieldOccurrence, if j ∈ A then
          ENNReal.ofReal (‖K y A‖ * c.val^A.card * Real.exp (a.val * anchoredTreeLength A))
          else 0) (u 0)).trans' (by
            simpa only [if_pos (hm 0)] using
              (ENNReal.le_tsum (f := fun A : Finset FieldOccurrence => if u 0 ∈ A then
                ENNReal.ofReal (‖K y A‖ * c.val^A.card * Real.exp (a.val * anchoredTreeLength A))
                else 0) S))
      have hsum : (∑ i : Fin 4, Real.sqrt (v (x.val i))) ≤ 4 * L := by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hspace i)
      have hexp : Real.exp (-(a.val * L)) ≤ H x := by
        simp only [H, f, ← Real.exp_sum, ← Finset.mul_sum]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left hsum (div_nonneg a.property.le (by norm_num : (0 : ℝ) ≤ 4))]
      have hnorm : ‖initialEndpoint_fermiKernel (K y) (p y) 4 rgLocalQuarticLabels x.val‖ =
          ‖K y S‖ := by
        unfold initialEndpoint_fermiKernel
        rw [norm_mul, infraredFermiPhase_norm, mul_one, initialEndpoint_orderedSupport_norm]
        rw [if_pos hu]
        apply congrArg (fun A : Finset FieldOccurrence => ‖K y A‖)
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and, S, u]
      rw [hnorm]
      have hden : 0 < c.val^4 * Real.exp (a.val * L) := by positivity [c.property]
      calc
        ‖K y S‖ ≤ b / (c.val^4 * Real.exp (a.val * L)) :=
          (le_div_iff₀ hden).2 (by rwa [← mul_assoc])
        _ = (b / c.val^4) * Real.exp (-(a.val * L)) := by
          rw [Real.exp_neg]
          ring
        _ ≤ G x := mul_le_mul_of_nonneg_left hexp (by positivity [c.property])
    · unfold initialEndpoint_fermiKernel
      rw [initialEndpoint_orderedSupport_repeated _ _ hu, zero_mul, norm_zero]
      exact mul_nonneg (by positivity [c.property]) (hHnonneg x)
  constructor
  · exact movingFirstIntegration_uniformSeriesContinuous _ G
      (fun x => movingFirstStep_fermiCoefficient_continuous K p hK hp _ _ _) hG hdom
  · intro y
    have hs := hG.of_nonneg_of_le (fun _ => norm_nonneg _) (hdom y)
    calc
      _ ≤ ∑' x, G x := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (hdom y) hG)
      _ ≤ C * b := by
        dsimp only [G]
        rw [tsum_mul_left]
        calc
          _ ≤ (b / c.val^4) * (1 + ∑' x, H x) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity [c.property])
          _ = _ := by dsimp only [C]; ring

omit [LinearOrder FieldOccurrence] in
/-- The localized quartic of the physical interaction is the anchored
Fourier sum of the actual phased coefficient in the local label order. -/
theorem movingFirstStep_quarticLocalValue_eq (W : RenormalizedQuasiparticleInteraction) :
    rgOrderedKernelQuarticLocalValue W.localResonantKernel =
      ∑' x : RGAnchoredPositionTuple 3, W.kernel 4 rgLocalQuarticLabels x.val := by
  unfold rgOrderedKernelQuarticLocalValue rgOrderedKernelFermiJet
  rw [rgOrderedKernelFourier_at_Fermi_eq_tsum]
  have hs : (∑ i : Fin 4, infraredSignedMomentum (rgLocalQuarticLabels i)
      (W.fermiPoint (infraredLabelFlavor (rgLocalQuarticLabels i)))) = 0 := by
    simp [Fin.sum_univ_succ, rgLocalQuarticLabels, infraredSignedMomentum, infraredLabelFlavor]
  have hr : InfraredReciprocalMomentum (0 : ℝ × ℝ) := by
    exact ⟨0, 0, by simp; rfl⟩
  simp only [RenormalizedQuasiparticleInteraction.localResonantKernel, hs, if_pos hr]

end TiltedIsing.Impl.RG
