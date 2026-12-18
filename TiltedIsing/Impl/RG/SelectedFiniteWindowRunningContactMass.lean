-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactVariation
public import TiltedIsing.Impl.Reference.PositionShellWithContacts
import Mathlib.Tactic

/-! # Mass of signed ordinary contacts after kinetic subtraction -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The mass of the signed contact block has the same limit as the finite
sum of weighted moduli of its limiting amplitudes. The spatial period
may move along the filter. -/
theorem nativePositionContactAtoms_torus_mass_tendsto_of_signedAmplitudes
    {ι : Type*} {C : Fin 2 → Type*} (l : Filter ι)
    (labels : NativePositionWordLabels C) (m : Fin 2) [Fintype (C m)]
    (T : ι → ℝ) (κ ρ R : ℝ) (hT : ∀ x, 0 < R*T x)
    (a b : ι → ∀ n, C n → ℂ) (v : C m → ℂ)
    (h : ∀ p, Tendsto (fun x => a x m p - b x m p) l (𝓝 (v p))) :
    Tendsto (fun x =>
      haveI : Fact (0 < R*T x) := ⟨hT x⟩
      nativeJetFamilyMass (labels.degree m) (T x) κ ρ R R (labels.directions m)
        (nativePositionContactAtoms labels (a x) m - nativePositionContactAtoms labels (b x) m))
      l (𝓝 (∑ p, ENNReal.ofReal (nativeJetContactWeight m.val ρ R (labels.directions m p)) *
        ‖v p‖ₑ)) := by
  have hsum := tendsto_finsetSum Finset.univ fun p _ =>
    ENNReal.Tendsto.const_mul (h p).enorm
      (Or.inr (ENNReal.ofReal_ne_top (r := nativeJetContactWeight m.val ρ R (labels.directions m p))))
  apply hsum.congr
  intro x
  let : Fact (0 < R*T x) := ⟨hT x⟩
  rw [nativePositionContactAtoms_torus_differenceMass_eq, tsum_fintype]

/-- If the masses and residual slopes vanish in the signed limit, the
ordinary contact mass tends to the mass of the single running quartic. -/
theorem nativePositionOrdinaryContactMass_tendsto_of_prescribedAmplitudes
    {ι : Type*} (l : Filter ι) (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (T : ι → ℝ) (κ ρ R : ℝ) (hR : 0 < R) (hT : ∀ x, 0 < R*T x)
    (a b : ι → ∀ n, NativePositionLocalLabel n → ℂ)
    (h : ∀ p, Tendsto (fun x => a x 0 p - b x 0 p) l
      (𝓝 (nativePositionPrescribedOrdinaryContacts D g j p))) :
    Tendsto (fun x =>
      haveI : Fact (0 < R*T x) := ⟨hT x⟩
      let labels := nativePositionLocalWordLabels
      nativeJetFamilyMass (labels.degree 0) (T x) κ ρ R R (labels.directions 0)
        (nativePositionContactAtoms labels (a x) 0 - nativePositionContactAtoms labels (b x) 0))
      l (𝓝 (ENNReal.ofReal (ρ^4) *
        ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients j).quartic /
          ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ₑ)) := by
  classical
  have hlim := nativePositionContactAtoms_torus_mass_tendsto_of_signedAmplitudes
    l nativePositionLocalWordLabels 0 T κ ρ R hT a b _ h
  let p₀ : NativePositionLocalLabel 0 := Sum.inr nativePositionLocalQuarticColors
  rw [Finset.sum_eq_single p₀] at hlim
  · have hw : nativeJetContactWeight 0 ρ R (nativePositionLocalWordLabels.directions 0 p₀) = ρ^4 := by
      unfold nativeJetContactWeight
      change max 0 (ρ^4 * (Real.sqrt R)^4 * R^(ordinaryJetOrder
        (fun _ : Fin 4 => []) + 0) / R^2) = _
      simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, add_zero, pow_zero, mul_one]
      rw [show (Real.sqrt R)^4 = R^2 by
        rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hR.le]]
      rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne'), max_eq_right (by positivity)]
    have hp : nativePositionPrescribedOrdinaryContacts D g j p₀ =
        ((packet7C3NativeOrdinaryHistory D g).localCoefficients j).quartic /
          ((packet7C3Parameters D).sqrtDisc : ℂ)^2 := by
      simp [p₀, nativePositionPrescribedOrdinaryContacts]
    simpa only [Fin.val_zero, hw, hp] using hlim
  · intro p _ hp
    have hz : nativePositionPrescribedOrdinaryContacts D g j p = 0 := by
      cases p with
      | inl p => simp [nativePositionPrescribedOrdinaryContacts]
      | inr β =>
        have hβ : β ≠ nativePositionLocalQuarticColors :=
          fun he => hp (congrArg Sum.inr he)
        simp [nativePositionPrescribedOrdinaryContacts, hβ]
    simp [hz]
  · simp

/-- A strict running quartic budget controls the actual signed contact
mass after the cutoff limit and then the period limit. The cutoff
threshold may depend on the period. -/
theorem nativePositionOrdinaryContactMass_eventually_le_of_iteratedAmplitudes
    {ι α : Type*} (l : Filter ι) (k : Filter α)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (T : ι → ℝ) (κ ρ R : ℝ) (hR : 0 < R) (hT : ∀ x, 0 < R*T x)
    (a b : ι → α → ∀ n, NativePositionLocalLabel n → ℂ)
    (v : ι → NativePositionLocalLabel 0 → ℂ) (cap : ℝ≥0∞)
    (hcap : ENNReal.ofReal (ρ^4) *
      ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients j).quartic /
        ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ₑ < cap)
    (hCut : ∀ᶠ x in l, ∀ p, Tendsto (fun y => a x y 0 p - b x y 0 p) k (𝓝 (v x p)))
    (hPeriod : ∀ p, Tendsto (fun x => v x p) l
      (𝓝 (nativePositionPrescribedOrdinaryContacts D g j p))) :
    ∀ᶠ x in l, ∀ᶠ y in k,
      haveI : Fact (0 < R*T x) := ⟨hT x⟩
      let labels := nativePositionLocalWordLabels
      nativeJetFamilyMass (labels.degree 0) (T x) κ ρ R R (labels.directions 0)
        (nativePositionContactAtoms labels (a x y) 0 - nativePositionContactAtoms labels (b x y) 0) ≤ cap := by
  let V (x : ι) : ∀ n, NativePositionLocalLabel n → ℂ :=
    Fin.cases (motive := fun n => NativePositionLocalLabel n → ℂ) (v x) (fun _ _ => 0)
  let Z (_ : ι) : ∀ n, NativePositionLocalLabel n → ℂ := fun _ _ => 0
  have hV := nativePositionOrdinaryContactMass_tendsto_of_prescribedAmplitudes l D g j
    T κ ρ R hR hT V Z (by simpa only [V, Z, Fin.cases_zero, sub_zero] using hPeriod)
  filter_upwards [hV.eventually_lt_const hcap, hCut] with x hx hCutx
  let : Fact (0 < R*T x) := ⟨hT x⟩
  have hLimit := nativePositionContactAtoms_torus_mass_tendsto_of_signedAmplitudes
    k nativePositionLocalWordLabels 0 (fun _ => T x) κ ρ R (fun _ => hT x) (a x) (b x)
    (v x) hCutx
  have hx' : (∑ p, ENNReal.ofReal (nativeJetContactWeight 0 ρ R
      (nativePositionLocalWordLabels.directions 0 p)) * ‖v x p‖ₑ) < cap := by
    rw [nativePositionContactAtoms_torus_differenceMass_eq, tsum_fintype] at hx
    simpa only [V, Z, Fin.cases_zero, sub_zero, Fin.val_zero] using hx
  exact (hLimit.eventually_lt_const hx').mono fun _ hy => hy.le

end TiltedIsing.Impl.Reference.Packet7R1
