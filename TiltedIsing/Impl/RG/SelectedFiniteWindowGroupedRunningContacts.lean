-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedConnectedCutBudget
public import TiltedIsing.Impl.RG.SelectedFiniteWindowRestoredContactBudget
public import TiltedIsing.Impl.RG.SelectedFiniteWindowRunningContactMass
import TiltedIsing.Impl.Reference.PositionKineticContactDifference

/-! # Running mass of the restored grouped ordinary contacts -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The ordered ordinary Taylor amplitude of one grouped positive cut
in outgoing field units. -/
@[expose] noncomputable def finiteWindowGroupedOrdinaryRestoredTerm
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (l : NativePositionLocalLabel 0) (p : Σ r : ℕ, FiniteWindowGroupedCutIndex r) : ℂ :=
  let T := packet7InitialRadius w.D/2*w.L
  let R := ((2 : ℝ)^j)⁻¹
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let z := zAt w g (j+1)
  let I := Σ r : ℕ, FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let d (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
  let ν (p : I) := finiteWindowGroupedCutMeasure w g j U Fin.elim0 Fin.elim0 p.2.1 p.2.2
  let trim (p : I) := nativePositionTrimOfPositiveAtMostTwo (d p)
    (K p).degree_even (K p).degree_pos (Nat.zero_le 2)
  nativePositionContactAmplitude (trim p) (nativePositionTrimGeometryT T R hR)
    (K p).colors (1+z) (ν p) l

/-- The ordinary local amplitude sums the signed contributions at each
ordered label before the kinetic subtraction. -/
@[expose] noncomputable def finiteWindowGroupedOrdinaryRestoredAmplitude
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (l : NativePositionLocalLabel 0) : ℂ :=
  ∑' p, finiteWindowGroupedOrdinaryRestoredTerm w g j U l p

/-- A common envelope for the individual signed cut amplitudes passes
their limits to the actual restored contact with its kinetic atom removed. -/
theorem finiteWindowGroupedOrdinaryContact_tendsto_of_cutAmplitudes
    {ι : Type*} (l : Filter ι) (w : ι → Window) (g : ℝ) (j : ℕ) (U : ι → SelectedPlaneWords)
    (lab : NativePositionLocalLabel 0) {z : ℂ} (hz : 1 + z ≠ 0)
    (hRatio : Tendsto (fun x => zAt (w x) g (j+1)) l (𝓝 z))
    (v : (Σ r : ℕ, FiniteWindowGroupedCutIndex r) → ℂ)
    (e : (Σ r : ℕ, FiniteWindowGroupedCutIndex r) → ℝ≥0∞)
    (hE : (∑' p, e p) ≠ ⊤)
    (hBound : ∀ᶠ x in l, ∀ p, ‖finiteWindowGroupedOrdinaryRestoredTerm (w x) g j (U x) lab p‖ₑ ≤ e p)
    (hLimit : ∀ p, Tendsto (fun x => finiteWindowGroupedOrdinaryRestoredTerm (w x) g j (U x) lab p)
      l (𝓝 (v p))) :
    Tendsto (fun x => finiteWindowGroupedOrdinaryRestoredAmplitude (w x) g j (U x) lab -
      finiteWindowKineticContacts (zAt (w x) g (j+1)) 0 lab)
      l (𝓝 ((∑' p, v p) - finiteWindowKineticContacts z 0 lab)) := by
  apply (tendsto_tsum_of_enorm_le_envelope _ v e hE hBound hLimit).sub
  rcases lab with ⟨β, _ | ⟨field, axis⟩⟩ | β
  · simpa only [finiteWindowKineticContacts, Fin.cases_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) l (𝓝 0))
  · change Tendsto (fun x => if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1
      then (1 + zAt (w x) g (j+1))⁻¹ * zAt (w x) g (j+1) *
        (if axis = 0 then 1 else Complex.I * (if (β 0).1 then 1 else -1)) else 0)
      l (𝓝 (if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then
        (1+z)⁻¹ * z * (if axis = 0 then 1 else Complex.I * (if (β 0).1 then 1 else -1)) else 0))
    by_cases h : field = 1 ∧ β = nativePositionLocalPairColors (β 0).1
    · simp only [ite_eq_left h]
      exact (((hRatio.const_add 1).inv₀ hz).mul hRatio).mul_const _
    · simpa only [ite_eq_right h] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) l (𝓝 0))
  · simpa only [finiteWindowKineticContacts, Fin.cases_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) l (𝓝 0))

/-- A running quartic cap with strict slack pays the actual grouped ordinary
contact block on a cutoff-first physical-period tail, given its signed
label limits and finite pretrim mass on that tail. -/
theorem finiteWindowGroupedOrdinaryContactMass_eventually_le_of_iteratedAmplitudes
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (κ ρ : ℝ)
    (U : {L : ℝ // 0 < L} → ℕ → SelectedPlaneWords)
    (a : {L : ℝ // 0 < L} → NativePositionLocalLabel 0 → ℂ) (cap : ℝ≥0∞) :
    let Side := {L : ℝ // 0 < L}
    let l : Filter Side := comap Subtype.val atTop
    let w (L : Side) (N : ℕ) : Window := ⟨D,L.val,L.property,N⟩
    let R := ((2 : ℝ)^j)⁻¹
    let T (L : Side) := packet7InitialRadius D/2*L.val
    let M (L : Side) (N : ℕ) :=
      haveI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      haveI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
      ∑' r, finiteWindowGroupedCutMass (r := r) (w L N) g j κ ρ R R (U L N) Fin.elim0 Fin.elim0
    let z (L : Side) (N : ℕ) := zAt (w L N) g (j+1)
    let A (L : Side) (N : ℕ) (p : NativePositionLocalLabel 0) :=
      finiteWindowGroupedOrdinaryRestoredAmplitude (w L N) g j (U L N) p -
        finiteWindowKineticContacts (z L N) 0 p
    ENNReal.ofReal (ρ^4) *
      ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients (j+1)).quartic /
        ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ₑ < cap →
    (∀ᶠ L in l, ∀ᶠ N in atTop, M L N < ⊤) →
    (∀ᶠ L in l, ∀ p, Tendsto (fun N => A L N p) atTop (𝓝 (a L p))) →
    (∀ p, Tendsto (fun L => a L p) l (𝓝 (nativePositionPrescribedOrdinaryContacts D g (j+1) p))) →
    ∀ᶠ L in l, ∀ᶠ N in atTop,
      haveI : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos (inv_pos.mpr (pow_pos zero_lt_two _)))
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      let labels := nativePositionLocalWordLabels
      M L N < ⊤ ∧
      nativeJetFamilyMass (m := 0) (labels.degree 0) (T L) κ ρ (R/2) (R/2)
        (labels.directions 0) (fun p => VectorMeasure.dirac 0 (A L N p)) ≤ cap := by
  intro Side l w R T M z A hcap hM hCut hPeriod
  let F (L : Side) (N : ℕ) : ∀ n, NativePositionLocalLabel n → ℂ :=
    Fin.cases (motive := fun n => NativePositionLocalLabel n → ℂ)
      (finiteWindowGroupedOrdinaryRestoredAmplitude (w L N) g j (U L N)) (fun _ _ => 0)
  have hR : 0 < R/2 := half_pos (inv_pos.mpr (pow_pos zero_lt_two _))
  have hT (L : Side) : 0 < (R/2)*T L :=
    mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)
  have hMass := nativePositionOrdinaryContactMass_eventually_le_of_iteratedAmplitudes
    l atTop D g (j+1) T κ ρ (R/2) hR hT F (fun L N => finiteWindowKineticContacts (z L N))
    a cap hcap hCut hPeriod
  filter_upwards [hM, hMass] with L hML hL
  filter_upwards [hML, hL] with N hMN hMassN
  refine ⟨hMN, ?_⟩
  have hEq (p : NativePositionLocalLabel 0) :
      (nativePositionContactAtoms nativePositionLocalWordLabels (F L N) 0 -
        nativePositionContactAtoms nativePositionLocalWordLabels (finiteWindowKineticContacts (z L N)) 0) p =
        VectorMeasure.dirac 0 (A L N p) := by
    ext S hS
    by_cases h0 : 0 ∈ S <;> simp [nativePositionContactAtoms, hS, h0, F, A]
  exact (funext hEq) ▸ hMassN

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
