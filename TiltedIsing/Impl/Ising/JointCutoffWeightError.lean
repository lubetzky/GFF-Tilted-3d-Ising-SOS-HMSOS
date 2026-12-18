-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffTranslateNodes
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceTranslations
import Mathlib

/-!
# Rooted finite-band weight error

This module combines the summable translate tails with the interval count and the nonpositive
infinite-height correction (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft
open Filter

/-- A slope-compatible matching used to present the infinite-height contour potential on its
common quotient carrier. The nonintegral threshold `1/2` selects a compatible periodic matching;
this records the source's reference sector, the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
noncomputable def physicalRootGammaMatching (n Θ₁ Θ₂ : ℕ+) :
    HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) :=
  Classical.choose (gammaCompatible_nonempty n Θ₁ Θ₂ (1 / 2) (by
    intro z hz
    have hz' : (z : ℝ) * 2 = 1 := by linarith
    have hi : z * 2 = 1 := by exact_mod_cast hz'
    omega))

theorem physicalRootGammaMatching_mem (n Θ₁ Θ₂ : ℕ+) :
    physicalRootGammaMatching n Θ₁ Θ₂ ∈ gammaCompatible n Θ₁ Θ₂ :=
  Classical.choose_spec (gammaCompatible_nonempty n Θ₁ Θ₂ (1 / 2) (by
    intro z hz
    have hz' : (z : ℝ) * 2 = 1 := by linarith
    have hi : z * 2 = 1 := by exact_mod_cast hz'
    omega))

/-- The canonical rooted interface support on the selected Gamma-compatible quotient carrier.
Its underlying physical disagreement surface is independent of the chosen finite witness in the
rooted interface. -/
@[expose] noncomputable def physicalRootMatchingSupport
    {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ (physicalRootGammaMatching n Θ₁ Θ₂))) :=
  physicalMatchingRootSupport (physicalRootGammaMatching n Θ₁ Θ₂)
    (physicalRootGammaMatching_mem n Θ₁ Θ₂) I

/-- The infinite-height rooted correction in the Gamma-compatible contour carrier. -/
@[expose] noncomputable def physicalRootClusterPotential (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ :=
  clusterPotential (matchingSectorUrsellTupleTerm β) matchingSectorUrsellTupleTouches
    (physicalRootMatchingSupport I)

/-- The limiting rooted weight used in `eq:ising-cutoff-weight-error`. -/
@[expose] noncomputable def isingRootedInfiniteHeightWeight (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ :=
  Real.exp (-β * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂) +
    physicalRootClusterPotential β I)

private theorem tiltedConfigs_mono_cutoff
    (n Θ₁ Θ₂ : ℕ+) {N M : ℕ} (hNM : N ≤ M) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N) :
    σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  rcases hσ with ⟨hperiod, hbottom, htop⟩
  refine ⟨hperiod, ?_, ?_⟩
  · intro c hc
    have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
    change (c.2.2 : ℝ) + 1 / 2 <
      -(M : ℝ) - ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) at hc
    apply hbottom c
    change (c.2.2 : ℝ) + 1 / 2 <
      -(N : ℝ) - ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))
    linarith
  · intro c hc
    have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
    change (M : ℝ) - ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) <
      (c.2.2 : ℝ) + 1 / 2 at hc
    apply htop c
    change (N : ℝ) - ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) <
      (c.2.2 : ℝ) + 1 / 2
    linarith

/-- The quotient support cannot exceed the source area: it is an image of the fundamental-cell
disagreement bonds, whose cardinality is `isingEnergy` (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem physicalRootMatchingSupport_card_le_energy
    {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    (physicalRootMatchingSupport I).card ≤ TiltedIsing.isingEnergy n I.1.1 := by
  classical
  let N₀ := I.1.2.choose
  have hcfg := I.1.2.choose_spec.1
  have hfinite := interfaceCellBonds_finite n Θ₁ Θ₂ N₀ I.1.1 hcfg
  have hphysical :
      (physicalInterfaceRootSupport n Θ₁ Θ₂ I).card ≤
        TiltedIsing.isingEnergy n I.1.1 := by
    change ((hfinite.toFinset).image
      (fun b => (QuotientAddGroup.mk b.1, b.2))).card ≤ _
    calc
      _ ≤ hfinite.toFinset.card := Finset.card_image_le
      _ = (interfaceCellBonds n I.1.1).ncard :=
        (Set.ncard_eq_toFinset_card _ hfinite).symm
      _ = TiltedIsing.isingEnergy n I.1.1 := interfaceCellBonds_ncard n I.1.1
  simpa [physicalRootMatchingSupport, physicalMatchingRootSupport] using hphysical

/-- The limiting correction is nonpositive, since the finite one-sheet correction is
nonpositive at every sufficiently large height and converges to the common-carrier potential.
The height cutoff only changes the finite cylinder used to represent the same rooted interface. -/
theorem physicalRootClusterPotential_nonpos
    (hP : RootedPolymerConvergenceInput) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂),
        physicalRootClusterPotential β I ≤ 0 := by
  classical
  obtain ⟨Cρ, cρ, βR, hCρ, hcρ, hβR, hRestricted⟩ :=
    st_ising_restricted_gas hP
  refine ⟨βR, hβR, ?_⟩
  intro β hβ n Θ₁ Θ₂ I
  let M := physicalRootGammaMatching n Θ₁ Θ₂
  have hM : M ∈ gammaCompatible n Θ₁ Θ₂ := physicalRootGammaMatching_mem n Θ₁ Θ₂
  let A := physicalRootMatchingSupport I
  have hLimit := hRestricted β hβ M hM
  have hEventually : ∀ᶠ N : ℕ in atTop,
      clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
        matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M) A N ≤ 0 := by
    let N₀ := I.1.2.choose
    have hcfg₀ := I.1.2.choose_spec.1
    have hBubble₀ := I.1.2.choose_spec.2
    filter_upwards [Filter.eventually_atTop.2 ⟨N₀, fun N hN => hN⟩] with N hN
    have hcfgN := tiltedConfigs_mono_cutoff n Θ₁ Θ₂ hN I.1.1 hcfg₀
    have hBubbleN := physicalInterface_bubbleFree_changeCutoff n Θ₁ Θ₂ N₀ N
      I.1.1 hcfg₀ hcfgN hBubble₀
    let Icut : ErasureInterface n Θ₁ Θ₂ N := ⟨⟨I.1.1, hcfgN⟩, hBubbleN⟩
    let F := oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N Icut M hM
    have hspin : Icut.1.1 = interfaceVerticalTranslate I.1.1 0 := by
      change I.1.1 = interfaceVerticalTranslate I.1.1 0
      funext c
      simp [interfaceVerticalTranslate, Prod.add_def]
    have hShiftF := physicalMatchingFiniteInterface_support_eq_shiftedRoot
      M hM N Icut I 0 hspin
    have hShiftRoot : physicalMatchingShiftedSupport M hM I 0 =
        physicalMatchingRootSupport M hM I := by
      unfold physicalMatchingShiftedSupport physicalMatchingRootSupport
      unfold physicalQuotientShiftedSupport
      have hsource : Finset.image (physicalQuotientVerticalShift n Θ₁ Θ₂ 0)
          (physicalInterfaceRootSupport n Θ₁ Θ₂ I) =
          physicalInterfaceRootSupport n Θ₁ Θ₂ I := by
        have hShift : physicalQuotientVerticalShift n Θ₁ Θ₂ 0 = id := by
          funext p
          cases p with
          | mk q i =>
            obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
            have hzero : (0, 0, 0) ∈ physicalLattice n Θ₁ Θ₂ := by
              exact ⟨(0, 0), by simp [physicalPeriods]⟩
            simp [physicalQuotientVerticalShift, hzero]
        rw [hShift, Finset.image_id]
      rw [hsource]
    have hFRoot : F.support = A := hShiftF.symm.trans hShiftRoot
    have hFinite := hLimit.2.2.2.2 N Icut
    have hcutEq : oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N Icut =
        clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
          matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M) A N := by
      simpa [F, hFRoot, A] using hFinite.1
    rw [← hcutEq]
    exact hFinite.2.1
  have hTendsto := hLimit.2.2.1 A
  exact le_of_tendsto hTendsto hEventually

/-- **Statement — `eq:ising-cutoff-weight-error`**
(eq. (6.46) [`eq:ising-cutoff-weight-error`]).

Verbatim Lean statement:

```lean
theorem eq_ising_cutoff_weight_error (hP : RootedPolymerConvergenceInput) :
    ∀ s : ℝ, 0 ≤ s →
      ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → ∀ (n Θ₁ Θ₂ : ℕ+)
          (hθ₁ : ((Θ₁ : ℕ) : ℝ) / (n : ℕ) ≤ s)
          (hθ₂ : ((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ s)
          (N : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂),
          |isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N I -
            isingRootedInfiniteHeightWeight β I| ≤
            (C / (N : ℕ)) *
              Real.exp (-β * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
                torusArea n Θ₁ Θ₂)) *
              (TiltedIsing.isingEnergy n I.1.1 + 1)
```

* The compact positive slope range and large inverse temperature: `s`, `hθ₁`, `hθ₂`, and `β₀`.
* The rooted interface conditioned on one sheet: `I` and `isingRootedOneSheetCutoffWeight`.
* The infinite-height rooted weight: `isingRootedInfiniteHeightWeight`, whose correction is the
  convergent potential on the canonical Gamma-compatible carrier.
* The area and excess energy: `isingEnergy` and `torusArea` in the exponent and area factor.
* The cutoff error and uniform constant: the displayed inequality and `C`, independent of `I` and
  `N` for the fixed compact slope range.
* Rooted-polymer convergence: `hP`, the rooted cluster-expansion condition. -/
theorem eq_ising_cutoff_weight_error
    (hP : RootedPolymerConvergenceInput) :
    ∀ s : ℝ, 0 ≤ s →
      ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → ∀ (n Θ₁ Θ₂ : ℕ+)
          (hθ₁ : ((Θ₁ : ℕ) : ℝ) / (n : ℕ) ≤ s)
          (hθ₂ : ((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ s)
          (N : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂),
          |isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N I -
            isingRootedInfiniteHeightWeight β I| ≤
            (C / (N : ℕ)) *
              Real.exp (-β * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
                torusArea n Θ₁ Θ₂)) *
              (TiltedIsing.isingEnergy n I.1.1 + 1) := by
  classical
  intro s hs
  obtain ⟨Cδ, cδ, βδ, hCδ, hcδ, hβδ, hTranslate⟩ :=
    prop_ising_joint_cutoff_translate_error hP s hs
  obtain ⟨Cρ, cρ, βρ, hCρ, hcρ, hβρ, hRestricted⟩ :=
    st_ising_restricted_gas hP
  obtain ⟨βU, hβU, hPotentialNonpos⟩ := physicalRootClusterPotential_nonpos hP
  let Ccount := 4 + 4 * s
  let βeps := max 1 (Real.log Cδ / cδ + 1)
  let β₀ := max βδ (max βρ (max βU βeps))
  let C := (1 + Ccount) / 2
  have hCcount : 0 < Ccount := by dsimp [Ccount]; positivity
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hβepsPos : 0 < βeps := by dsimp [βeps]; positivity
  have hβpos : 0 < β₀ := by
    dsimp [β₀]
    positivity
  refine ⟨C, β₀, hCpos, hβpos, ?_⟩
  intro β hβ n Θ₁ Θ₂ hθ₁ hθ₂ N I
  let M := physicalRootGammaMatching n Θ₁ Θ₂
  have hM : M ∈ gammaCompatible n Θ₁ Θ₂ := physicalRootGammaMatching_mem n Θ₁ Θ₂
  have hβδβ : βδ ≤ β := le_trans (le_max_left _ _) hβ
  have hβρβ : βρ ≤ β := by
    calc
      βρ ≤ max βρ (max βU βeps) := le_max_left _ _
      _ ≤ max βδ (max βρ (max βU βeps)) := le_max_right _ _
      _ ≤ β := hβ
  have hβepsβ : βeps ≤ β := by
    calc
      βeps ≤ max βU βeps := le_max_right _ _
      _ ≤ max βρ (max βU βeps) := le_max_right _ _
      _ ≤ max βδ (max βρ (max βU βeps)) := le_max_right _ _
      _ ≤ β := hβ
  have hratio : Real.log Cδ / cδ + 1 ≤ β :=
    le_trans (le_max_right _ _) hβepsβ
  have hlogBound : Real.log Cδ - cδ * β ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hratio hcδ.le
    have heq : cδ * (Real.log Cδ / cδ + 1) = Real.log Cδ + cδ := by
      field_simp [ne_of_gt hcδ]
    linarith
  let ε := Cδ * Real.exp (-cδ * β)
  have hεone : ε ≤ 1 := by
    dsimp [ε]
    calc
      Cδ * Real.exp (-cδ * β) = Real.exp (Real.log Cδ - cδ * β) := by
        rw [← Real.exp_log hCδ, ← Real.exp_add]
        congr 1
        rw [Real.log_exp]
        ring
      _ ≤ 1 := Real.exp_le_one_iff.mpr hlogBound
  have hTranslateData := hTranslate β hβδβ n Θ₁ Θ₂ hθ₁ hθ₂ (N : ℕ) M hM I
  let A := physicalRootMatchingSupport I
  let Uinf := physicalRootClusterPotential β I
  have hβUβ : βU ≤ β := by
    calc
      βU ≤ max βU βeps := le_max_left _ _
      _ ≤ max βρ (max βU βeps) := le_max_right _ _
      _ ≤ max βδ (max βρ (max βU βeps)) := le_max_right _ _
      _ ≤ β := hβ
  have hPotentialNonpos' : Uinf ≤ 0 := hPotentialNonpos β hβUβ I
  have hCardArea := physicalRootMatchingSupport_card_le_energy I
  have hTail :
      (∑ k : PhysicalInterfaceBandShifts I (N : ℕ),
        |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ (N : ℕ)
            (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)) - Uinf|) ≤
        ε * (TiltedIsing.isingEnergy n I.1.1 : ℝ) := by
    have hraw := hTranslateData.2
    have harea : (A.card : ℝ) ≤ (TiltedIsing.isingEnergy n I.1.1 : ℝ) := by
      exact_mod_cast hCardArea
    have hscaled := mul_le_mul_of_nonneg_left harea (by positivity : 0 ≤ ε)
    have htotal := hraw.trans hscaled
    change _ ≤ Cδ * Real.exp (-cδ * β) *
      (TiltedIsing.isingEnergy n I.1.1 : ℝ)
    simpa [A, Uinf, ε, physicalRootClusterPotential, physicalRootMatchingSupport] using htotal
  obtain ⟨N₀, hcfg₀, hBubble₀⟩ := I.1.2
  have hcountTranslate := interfaceBandTranslateCount_bound n Θ₁ Θ₂ N₀ I.1.1
    hcfg₀ hBubble₀ (N : ℕ)
  have hLip : 1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤
      1 + 2 * s := by linarith
  have hcountCard :
      ((Finset.univ : Finset (PhysicalInterfaceBandShifts I (N : ℕ))).card : ℝ) =
        (interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 (N : ℕ) : ℝ) := by
    have hcard :
        (Finset.univ : Finset (PhysicalInterfaceBandShifts I (N : ℕ))).card =
          Nat.card (PhysicalInterfaceBandShifts I (N : ℕ)) := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast hcard.trans (physicalInterfaceBandShifts_natCard I (N : ℕ))
  have hcount :
      |((Finset.univ : Finset (PhysicalInterfaceBandShifts I (N : ℕ))).card : ℝ) -
          2 * (N : ℕ)| ≤ Ccount * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) + 1) := by
    rw [hcountCard]
    calc
      |(interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 (N : ℕ) : ℝ) - 2 * (N : ℕ)| ≤
          2 * (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
            (TiltedIsing.isingEnergy n I.1.1 : ℝ) + 2 := hcountTranslate
      _ ≤ Ccount * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) + 1) := by
        have hE : 0 ≤ (TiltedIsing.isingEnergy n I.1.1 : ℝ) := by positivity
        dsimp [Ccount]
        nlinarith [mul_nonneg (sub_nonneg.mpr hLip) hE]
  have hFiniteSign : ∀ k : PhysicalInterfaceBandShifts I (N : ℕ),
      oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ (N : ℕ)
        (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)) ≤ 0 := by
    intro k
    have hdata := hRestricted β hβρβ M hM
    have hfin := hdata.2.2.2.2 (N : ℕ)
      (physicalBandErasureInterface (physicalInterfaceBandOfShift I k))
    exact hfin.2.1
  have hGeneric := rootedCutoffWeight_error_of_summedLogTail
    β ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂) Uinf
    (TiltedIsing.isingEnergy n I.1.1) (N : ℕ)
    (Finset.univ : Finset (PhysicalInterfaceBandShifts I (N : ℕ)))
    (fun k => oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ (N : ℕ)
      (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)))
    ε 1 Ccount (by exact_mod_cast N.pos) hεone (by norm_num) hPotentialNonpos'
    (by intro k hk; exact hFiniteSign k) hcount (by simpa only [one_mul] using hTail)
  rw [prop_ising_joint_cutoff_rooted_weight]
  calc
    _ ≤ Real.exp (-β * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
        torusArea n Θ₁ Θ₂)) * (1 + Ccount) *
          ((TiltedIsing.isingEnergy n I.1.1 : ℝ) + 1) / (2 * (N : ℝ)) := by
      simpa [isingRootedInfiniteHeightWeight, physicalRootClusterPotential,
        physicalRootMatchingSupport, Uinf] using hGeneric
    _ = C / (N : ℝ) *
        Real.exp (-β * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
          torusArea n Θ₁ Θ₂)) * (TiltedIsing.isingEnergy n I.1.1 + 1) := by
      dsimp [C]
      have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt N.pos)
      field_simp [hN]

end TiltedIsing.Impl.Ising

end
