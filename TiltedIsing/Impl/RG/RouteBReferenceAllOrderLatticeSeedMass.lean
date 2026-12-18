-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrderedSourceMass
public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun
import TiltedIsing.Impl.RG.RouteBReferenceSourceExteriorMass
import all TiltedIsing.Impl.RG.RouteBReferenceOrderedSectorSum
import Mathlib.Tactic

/-! # Sampled lattice endpoint mass at every source order -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow.TwoRun

/-- The all-order ordered UV endpoint spends one edge-colour factor per
source, with the sampled degree and displacement price. -/
theorem packet9RouteBReferenceAllOrderOrderedSeed_jointSectorMass_le
    (G : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (f m : ℕ) (C : ℝ≥0∞) {d κ τ : ℝ} (hd : 0 ≤ d) (hκ : 0 ≤ κ)
    (hRate : 12 * κ * Real.sqrt (infraredScale G.shell 0) ≤ 2 * τ)
    (hC : ∀ (l : Fin 3) (t : Bool),
      ‖c l (referenceLatticeOrientedFlavor G (if t then 0 else 1)) /
        ((infraredScale G.shell 0 : ℂ) *
          Weak51.packet9InitialDensity G g (if t then 1 else -1))‖ₑ ≤ C) :
    let s := infraredScale G.shell 0
    let w := packet7InitialRadius G / 2
    jointSectorMass (Item5Expansion.positiveWords
      (routeBReferencePhaseZeroOrderedSource G b g c W)) κ d s f m ≤
      if hf : 2 ≤ f then
        (ENNReal.ofReal (w^2 * s^(((m+1 : ℕ) : ℝ)-2)) *
          ((m+1).factorial : ℝ≥0∞) * C^(m+1)) * ENNReal.ofReal ((d*s/w)^f) *
          ((3 : ℝ≥0∞)^(m+1) * routeBReferenceSampledSourceRows G b τ (m+1) f hf (W f (m+1) hf))
      else 0 := by
  classical
  intro s w
  unfold jointSectorMass
  refine iSup_le fun u => ?_
  simp only [List.ofFn_succ, Item5Expansion.positiveWords]
  split_ifs with hh
  · let P := (ENNReal.ofReal (w^2 * s^(((m+1 : ℕ) : ℝ)-2)) *
        ((m+1).factorial : ℝ≥0∞) * C^(m+1)) * ENNReal.ofReal ((d*s/w)^f)
    apply le_trans _ (le_of_eq (congrArg (P * ·)
      (routeB_orderedSectorSum_sampled G b τ f m hh (W f (m+1) hh) u)))
    simp only [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun e => ?_
    let row (a : Fin f → JetLeg) (x : Fin f → Pt) :=
      ENNReal.ofReal
        (‖routeBReferencePhaseZeroOrderedSource G b g c W (e.val 0, List.ofFn (e.val ∘ Fin.succ))
          f a x‖ * (d^f / f.factorial) * s^(-engineeringDimension f (m+1)) *
          s^jetWordOrder a * Real.exp (κ * conditionalRGPositionTreeLength s
            (Fin.append x (anchor ∘ e.val))))
    have hSupport : Function.support (fun a => ∑' x, row a x) ⊆
        {a | ∀ i, (a i).2 = JetMultiIndex.zero} := by
      intro a ha
      by_contra hbad
      change ¬ (∀ i, (a i).2 = JetMultiIndex.zero) at hbad
      apply ha
      simp [row, routeBReferencePhaseZeroOrderedSource, hbad]
    refine (le_of_eq (tsum_subtype_eq_of_support_subset hSupport).symm).trans ?_
    refine ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun x => ?_
    let Ix := Σ n : ℕ, Fin n → CoefficientRgEdge
    let Bound (l : Ix) (e₀ : PosWord) : Prop :=
      let α := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a.val i).1)
      let y i := Sum.elim x (anchor ∘ l.2) (nativeUVC3LatticeSlots f l.1 hh i) -
        x ⟨0, by omega⟩
      ENNReal.ofReal (‖routeBReferencePhaseZeroOrderedSource G b g c W e₀ f a.val x‖ *
        (d^f / f.factorial) * s^(-engineeringDimension f l.1) * s^jetWordOrder a.val *
          Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ l.2)))) ≤
      (ENNReal.ofReal (w^2 * s^((l.1 : ℝ)-2)) * (l.1.factorial : ℝ≥0∞) * C^l.1) *
        ENNReal.ofReal ((d*s/w)^f) *
        (referencePlanar_steinerWeight τ (fun i => rgIntegerDisplacement (y i)) *
          ∑ χ, ‖routeBReferenceMixedSample G f l.1 hh b (W f l.1 hh χ α) y‖ₑ)
    let e₀ : PosWord := (e.val 0, List.ofFn (e.val ∘ Fin.succ))
    let index (l : List CoefficientRgEdge) : Ix := ⟨l.length, l.get⟩
    have h : Bound (index (e₀.1 :: e₀.2)) e₀ :=
      routeBReferencePhaseZeroOrderedSource_weighted_enorm_le_of_amplitudes G b g c W
        e₀ f hh a.val x C hd hκ hRate hC
    have he : e₀.1 :: e₀.2 = List.ofFn e.val := List.ofFn_succ.symm
    have hi : index (List.ofFn e.val) = ⟨m+1, e.val⟩ :=
      Fin.sigma_eq_of_eq_comp_cast List.length_ofFn (funext fun i => List.get_ofFn e.val i)
    rw [he, hi] at h
    exact h
  · simp [routeBReferencePhaseZeroOrderedSource, hh]

/-- The actual normalized all-order Taylor endpoint consumes the
inverse source factorial and at most twice the incoming field price. -/
theorem packet9RouteBReferenceAllOrderTaylorSeed_jointSectorMass_le
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
      V f m hf χ α r).variation Set.univ) ≠ ⊤)
    (κ d : ℝ) (hd : 0 ≤ d) (f m : ℕ)
    (hq : ‖(1 + nativeStepRatio (physicalNativeShellChart A) g 0)⁻¹‖ ≤ 2) :
    let G := physicalNativeShellChart A
    let s := infraredScale G.shell 0
    let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
    let U := Item5Expansion.positiveWords (routeBReferencePhaseZeroOrderedSource G b g c W)
    let X := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    jointSectorMass (Item5Expansion.positiveWords X.initial) κ d s f m ≤
      ((m+1).factorial : ENNReal)⁻¹ * jointSectorMass U κ (2*d) s f m := by
  intro G s W U X
  let z := 1 + nativeStepRatio G g 0
  let N (e : SourceWord) := sourceRGRawNormalize z (jetAntisymmetrize (U e))
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have hN := (routeB_jointSectorMass_normalize_le (fun e => jetAntisymmetrize (U e))
    κ d s hd hs.le f m z hq).trans
    (routeB_jointSectorMass_antisymmetrize_le U κ (2*d) s (by positivity) hs.le f m)
  refine le_trans ?_ (mul_le_mul' le_rfl hN)
  change _ ≤ ((m+1).factorial : ENNReal)⁻¹ * jointSectorMass N κ d s f m
  unfold jointSectorMass
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun y => ?_
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun e => ENNReal.tsum_le_tsum fun a =>
    ENNReal.tsum_le_tsum fun x => ?_
  have hRead : Item5Expansion.positiveWords X.initial (List.ofFn e.val) f a x =
      (((m+1).factorial : ℂ)⁻¹) * N (List.ofFn e.val) f a x := by
    simp only [X, N, U, List.ofFn_succ, Item5Expansion.positiveWords,
      packet9RouteBReferenceAllOrderTaylorRun, routeBTaylorSeed, List.length_cons, List.length_ofFn]
    rfl
  rw [hRead, norm_mul, norm_inv, Complex.norm_natCast]
  rw [← ENNReal.ofReal_natCast (m+1).factorial, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  ring

/-- The source factorial of the sampled ordered seed is cancelled by
the actual Taylor normalization before the field degrees are summed. -/
theorem packet9RouteBReferenceAllOrderTaylorSeed_degreeSum_le
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
      V f m hf χ α r).variation Set.univ) ≠ ⊤)
    (m : ℕ) (C : ENNReal) {d κ τ : ℝ} (hd : 0 ≤ d) (hκ : 0 ≤ κ)
    (hq : ‖(1 + nativeStepRatio (physicalNativeShellChart A) g 0)⁻¹‖ ≤ 2) :
    let G := physicalNativeShellChart A
    let s := infraredScale G.shell 0
    let w := packet7InitialRadius G / 2
    let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
    12 * κ * Real.sqrt s ≤ 2 * τ →
    (∀ (l : Fin 3) (t : Bool),
      ‖c l (referenceLatticeOrientedFlavor G (if t then 0 else 1)) /
        ((s : ℂ) * Weak51.packet9InitialDensity G g (if t then 1 else -1))‖ₑ ≤ C) →
    (∑' f, jointSectorMass (Item5Expansion.positiveWords
      (packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin).initial) κ d s f m) ≤
      (ENNReal.ofReal (w^2 * s^(((m+1 : ℕ) : ℝ)-2)) * C^(m+1) * 3^(m+1)) *
        (∑' f : ℕ, ENNReal.ofReal ((2*d*s/w)^f) *
          if hf : 2 ≤ f then routeBReferenceSampledSourceRows G b τ (m+1) f hf (W f (m+1) hf)
          else 0) := by
  intro G s w W hRate hC
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun f => ?_
  refine (packet9RouteBReferenceAllOrderTaylorSeed_jointSectorMass_le A b g c V hfin
    κ d hd f m hq).trans ?_
  have h := packet9RouteBReferenceAllOrderOrderedSeed_jointSectorMass_le G b g c W f m C
    (show 0 ≤ 2*d by positivity) hκ hRate hC
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  split_ifs with hf
  · let F : ENNReal := (m+1).factorial
    have hF : F⁻¹ * F = 1 := ENNReal.inv_mul_cancel
      (by dsimp only [F]; exact_mod_cast (m+1).factorial_ne_zero) (by simp [F])
    calc
      _ = (F⁻¹ * F) * ((ENNReal.ofReal (w^2 * s^(((m+1 : ℕ) : ℝ)-2)) * C^(m+1) *
          3^(m+1)) * (ENNReal.ofReal ((2*d*s/w)^f) *
          routeBReferenceSampledSourceRows G b τ (m+1) f hf (W f (m+1) hf))) := by
        dsimp only [F]
        ac_rfl
      _ = _ := by rw [hF, one_mul]
  · simp

end TiltedIsing.Impl.RG.Packet3
