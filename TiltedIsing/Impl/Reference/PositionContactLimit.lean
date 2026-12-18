-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellCarrier
public import TiltedIsing.Impl.Reference.LatticeContactLimit
import TiltedIsing.Impl.Reference.LabelledContacts
import Mathlib.Tactic

/-! # Contact-label consistency in the position-space comparison mass -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The finite local block is a position family at every period. -/
@[expose] noncomputable def nativePositionContactFamily
    {C : Fin 2 → Type*} (labels : NativePositionWordLabels C)
    (m : Fin 2) [Finite (C m)] (a : C m → ℂ) (T κ ρ R : ℝ) :
    nativeJetFiniteFamilies m.val (labels.degree m) T κ ρ R R (labels.directions m) :=
  ⟨fun l => VectorMeasure.dirac 0 (a l), by
    change nativeJetFamilyMassAt (m := m.val) (labels.degree m) T κ ρ R R (labels.directions m)
      (fun l => VectorMeasure.dirac 0 (a l)) < ⊤
    by_cases hT : 0 < R*T
    · letI : Fact (0 < R*T) := ⟨hT⟩
      rw [nativeJetFamilyMassAt, dite_eq_left hT]
      classical
      let := Fintype.ofFinite (C m)
      rw [nativeJetFamilyMass, tsum_fintype]
      apply ENNReal.sum_lt_top.mpr
      intro l _
      rw [nativeJetMass_dirac_contact ⟨.inl ⟨0, labels.positive m l⟩⟩]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top
    · simp [nativeJetFamilyMassAt, hT]⟩

private noncomputable def coincidentLatticeContacts
    {C : Fin 2 → Type*} (labels : NativePositionWordLabels C)
    (m : Fin 2) [Finite (C m)] (a : C m → ℂ) (T κ ρ R : ℝ) :
    nativeJetLatticeFamilies m.val (labels.degree m) T κ ρ R R
      (labels.directions m) (fun _ => 0) :=
  ⟨nativePositionContactFamily labels m a T κ ρ R, by
    intro l E _ hE
    exact VectorMeasure.dirac_apply_of_notMem fun h0 =>
      disjoint_left.mp hE h0 ⟨0, rfl⟩⟩

/-- On coincident contact labels the signed history limit transfers
to the full position norm. The site map used in the proof represents
only the contact block at the common origin. -/
theorem nativePositionContactLimit_of_signedHistories
    {C : Fin 2 → Type*} (labels : NativePositionWordLabels C) (m : Fin 2) [Finite (C m)]
    {J : C m → Type*} (T : ℝ → ℝ) (κ ρ R : ℝ) (j : ℕ)
    (hT : ∀ᶠ L in atTop, 0 < R*T L)
    (a finite : ℝ → ∀ l, J l → ℂ) (b plane : ∀ l, J l → ℂ)
    (rate majorant defect : ∀ l, J l → ℝ)
    (hMajorant : ∀ l, Summable (majorant l))
    (hDefect : ∀ l, Summable (defect l))
    (hP : ∀ l, Summable (fun i => b l i * plane l i))
    (hAmp : ∀ l i, Tendsto (fun L => a L l i) atTop (𝓝 (b l i)))
    (hRows : ∀ l, ∀ᶠ L in atTop, ∀ i,
      ‖finite L l i - plane l i‖ ≤ rate l i * (2^j/L^2) ∧
      ‖a L l i‖ * rate l i ≤ majorant l i ∧
      ‖a L l i - b l i‖ * ‖plane l i‖ ≤ defect l i) :
    let actual (L : ℝ) (l : C m) := ∑' i, a L l i * finite L l i
    let target (l : C m) := ∑' i, b l i * plane l i
    let U L := nativePositionContactFamily labels m (actual L) (T L) κ ρ R
    let V L := nativePositionContactFamily labels m target (T L) κ ρ R
    Tendsto (fun L => nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R
      (labels.directions m) (U L - V L)) atTop (𝓝 0) := by
  classical
  intro actual target U V
  let UL L := coincidentLatticeContacts labels m (actual L) (T L) κ ρ R
  let VL L := coincidentLatticeContacts labels m target (T L) κ ρ R
  let w (l : C m) := nativeJetContactWeight m.val ρ R (labels.directions m l)
  change Tendsto (fun L => nativeJetLatticeRealNorm m.val (labels.degree m) (T L) κ ρ R R
    (labels.directions m) (fun _ => 0) (UL L - VL L)) atTop (𝓝 0)
  refine (nativeJetLatticeContactLimit_of_signedHistories (labels.degree m)
    (labels.directions m) T κ ρ R R (fun _ => 0) j UL VL w
    (fun _ => le_max_left _ _) a finite b plane rate majorant defect hMajorant hDefect hP hAmp hRows ?_).2
  filter_upwards [hT] with L hL
  letI : Fact (0 < R*T L) := ⟨hL⟩
  refine ⟨hL, fun l => ?_⟩
  have hSub : (UL L - VL L).val.val l = VectorMeasure.dirac 0 (actual L l - target l) := by
    simp only [UL, VL, AddSubgroup.coe_sub, coincidentLatticeContacts, nativePositionContactFamily,
      Pi.sub_apply]
    ext E hE
    by_cases h0 : 0 ∈ E <;> simp [hE, h0]
  rw [hSub, nativeJetMass_dirac_contact ⟨.inl ⟨0, labels.positive m l⟩⟩, ← ofReal_norm,
    ← ENNReal.ofReal_mul' (norm_nonneg _)]
  simp only [w, nativeJetContactWeight, actual, target, ENNReal.ofReal_max, ENNReal.ofReal_zero,
    zero_max, ENNReal.ofReal_mul' (norm_nonneg _), ofReal_norm, le_rfl]

end TiltedIsing.Impl.Reference.Packet7R1
