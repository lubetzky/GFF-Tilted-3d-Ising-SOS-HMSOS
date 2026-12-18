-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridTwoSlot
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarFibre
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellAbsoluteRows
import TiltedIsing.Impl.RG.InfraredTorusTwistedFourier
import TiltedIsing.Impl.RG.InfraredTorusDistance
import Mathlib.Tactic

/-! # The three phase conventions of the two-slot readout

The canonical Hmsos coefficient lift uses, at a flavour twist `τ`, the leg character
`χ a = τ⁻¹` (black) or `τ` (white) of the flavour of `a`, in three places:

* the gauge of the relative periodized chart (`periodizedChart Γ gauge`, gauge
  `(χ (a l.succ)).compAddMonoidHom Γ.subtype`);
* the lift phase `hmsosSampledFiniteMixed_liftPhase τ` of an absolute lift of a
  quotient word, `∏ χ(ℓ_v)(z_v)` at absolute positions `z_v`;
* the absolute periodization `∑_{z lifts x} K z · ∏ χ(ℓ_i)(z_i)`.

The two-slot readout uses instead the row phase `finiteVolumeBBFGridRowPhase Γ τ` in
`G.periodize`, and, in the site-word row `GridModes.sourceWordRow`, the boundary
character `legBoundaryCharacter` on the period plus the leg gauge
`finiteVolumeBBFLegGauge` at the fundamental-domain representative. This file
proves that the two conventions agree:

* `periodize_eq_periodizedChart`: `G.periodize D …` is the canonical
  `periodizedChart` at `τ = G.flavorTwist D` (by `rfl`);
* `GridModes.sourceWordRow_eq_absolutePeriodization`: the site-word row is the
  factorial times the canonical absolute periodization with the canonical leg
  characters (image decomposition `z = image(x,0) + γ`);
* `GridModes.sourceWordRow_eq_liftPhaseFibre`: the same row as the canonical
  fibre sum over absolute lifts with `hmsosSampledFiniteMixed_liftPhase τ`, the form
  of `hmsosSampledFiniteMixed_planarWord`, for an arbitrary raw kernel;
* `physicalT3SourceWordRow_eq_liftPhaseFibre`: its physical instance, with the
  twist `G.flavorTwist (physicalNativeShellChart A)`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

local notation "Pt" => ℤ × ℤ

/-- The canonical leg character: the inverse twist on an even (black) label and
the twist on an odd (white) label. -/
@[expose] noncomputable def canonicalLegCharacter (τ : Fin 2 → AddChar Pt ℂ) (a : JetLeg) :
    AddChar Pt ℂ :=
  if a.1.val % 2 = 0 then (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)

/-- **Chart gauge.** The bulk periodization of the two-slot input is the canonical
relative periodized chart with gauge `(χ (a l.succ)).compAddMonoidHom Γ.subtype`
at the flavour twist `τ = G.flavorTwist D`. -/
theorem periodize_eq_periodizedChart {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) (D : AdaptedInfraredCutoffData)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (j : ℕ) (V : JetKernel D.shell.p)
    (hV : V.FiniteAt κ ρ (infraredScale D.shell j)) :
    let Γ := torusFirstStepModePeriodLattice S
    let τ := G.flavorTwist D
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then (τ (infraredLabelFlavor a.1))⁻¹
      else τ (infraredLabelFlavor a.1)
    let gauge (k : ℕ) (a : Fin (k + 2) → JetLeg) (l : Fin (k + 1)) :=
      (χ (a l.succ)).compAddMonoidHom Γ.subtype
    ∀ (hGauge : ∀ k a l z, ‖gauge k a l z‖ = 1) (hs : 0 < infraredScale D.shell j),
    G.periodize D hκ hρ j V hV =
      V.periodizedChart Γ gauge hGauge κ ρ (infraredScale D.shell j) hκ hρ hs hV := by
  intro Γ τ χ gauge hGauge hs
  rfl

/-- One absolute lift of a quotient leg: the image of `(x, γ)` is the
fundamental-domain representative of `x` translated by `γ`, so the canonical
leg character factors into the leg gauge and the boundary character. -/
theorem GridModes.canonicalLegCharacter_image {n : ℕ} (F : GridModes n) (a : JetLeg)
    (x : Pt ⧸ F.period) (γ : F.period) :
    canonicalLegCharacter F.twist a (infraredTorusImageEquiv F.period (x, γ)) =
      finiteVolumeBBFLegGauge F.period F.twist a.1 x * F.legBoundaryCharacter a.1 γ := by
  rw [infraredTorusImageEquiv_add, AddChar.map_add_eq_mul]
  unfold canonicalLegCharacter finiteVolumeBBFLegGauge GridModes.legBoundaryCharacter
  dsimp only
  split_ifs
  · exact congrArg₂ (· * ·) (AddChar.inv_apply' _ _) rfl
  · rfl

/-- The lifts of a quotient position vector are enumerated by the period shifts. -/
@[expose] noncomputable def relativeLiftEquiv (Γ : AddSubgroup Pt) {f : ℕ}
    (x : Fin f → Pt ⧸ Γ) :
    (Fin f → Γ) ≃ {z : Fin f → Pt // ∀ i, (z i : Pt ⧸ Γ) = x i} :=
  Equiv.ofBijective
    (fun γ => ⟨finiteVolumeRelativeImageEquiv Γ (Fin f) (x, γ),
      fun i => infraredTorusImageEquiv_quotient Γ (x i) (γ i)⟩)
    (by
      constructor
      · intro γ γ' h
        have h' := (finiteVolumeRelativeImageEquiv Γ (Fin f)).injective
          (congrArg Subtype.val h)
        exact congrArg Prod.snd h'
      · rintro ⟨z, hz⟩
        refine ⟨fun i => ((infraredTorusImageEquiv Γ).symm (z i)).2, Subtype.ext ?_⟩
        funext i
        change infraredTorusImageEquiv Γ (x i, ((infraredTorusImageEquiv Γ).symm (z i)).2) = z i
        have h1 : ((infraredTorusImageEquiv Γ).symm (z i)).1 = (z i : Pt ⧸ Γ) := rfl
        rw [← hz i, ← h1]
        exact (infraredTorusImageEquiv Γ).apply_symm_apply (z i))

/-- **Site-word phase.** The phased absolute site-word row of a raw kernel is the
factorial times the canonical absolute periodization with the canonical leg
characters of the grid twist. -/
theorem GridModes.sourceWordRow_eq_absolutePeriodization {n : ℕ} (F : GridModes n)
    (K : Raw) (w : HmsosSampledShellAbsoluteWord F.period n) :
    letI := F.sites
    F.sourceWordRow K w =
      ((2 * (w.1.val + 1)).factorial : ℂ)⁻¹ *
        hmsosSampledShell_absolutePeriodization F.period
          (fun z => K (2 * (w.1.val + 1)) (fun i => (w.2 i).1) z *
            ∏ i, canonicalLegCharacter F.twist (w.2 i).1 (z i)) (fun i => (w.2 i).2) := by
  let _ := F.sites
  unfold GridModes.sourceWordRow hmsosSampledShell_absolutePeriodization
    finiteVolumeRelativePeriodization
  congr 1
  rw [← (relativeLiftEquiv F.period (fun i => (w.2 i).2)).tsum_eq, ← tsum_mul_right]
  refine tsum_congr fun γ => ?_
  change _ = K _ _ (finiteVolumeRelativeImageEquiv F.period _ (_, γ)) *
    ∏ i, canonicalLegCharacter F.twist (w.2 i).1
      (infraredTorusImageEquiv F.period ((w.2 i).2, γ i))
  simp only [F.canonicalLegCharacter_image, Finset.prod_mul_distrib]
  ring

/-- **Lift phase.** The phased absolute site-word row of a raw kernel is the
canonical fibre sum over all absolute lifts of the quotient word, with the lift
phase `hmsosSampledFiniteMixed_liftPhase` of the grid twist and the complete
factorial: the form of `hmsosSampledFiniteMixed_planarWord` with `K` in place of
the canonical source-field difference. -/
theorem GridModes.sourceWordRow_eq_liftPhaseFibre {n : ℕ} (F : GridModes n)
    (K : Raw) (w : HmsosSampledShellAbsoluteWord F.period n) :
    letI := F.sites
    F.sourceWordRow K w =
      ∑' z : hmsosSampledShell_projectRunningWord F.period ⁻¹'
          {hmsosSampledFiniteMixed_toQuotientWord F.period w},
        hmsosSampledFiniteMixed_liftPhase F.twist z.val *
          ((z.val.1.val.factorial : ℂ)⁻¹ *
            K z.val.1.val (fun i => (z.val.2 i).1) (fun i => (z.val.2 i).2)) := by
  let _ := F.sites
  rw [F.sourceWordRow_eq_absolutePeriodization K w]
  let e := hmsosSampledFiniteMixed_planarFibreEquiv F.period
    (hmsosSampledFiniteMixed_toQuotientWord F.period w)
  unfold hmsosSampledShell_absolutePeriodization
  rw [← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  change _ = (∏ i, canonicalLegCharacter F.twist (w.2 i).1 (z.val i)) *
    (((2 * (w.1.val + 1)).factorial : ℂ)⁻¹ *
      K (2 * (w.1.val + 1)) (fun i => (w.2 i).1) z.val)
  ring

/-- The physical instance: the site-word row `physicalT3SourceWordRow` of the two-slot
readout is the canonical lift-phase fibre sum at the twist
`G.flavorTwist (physicalNativeShellChart A)`. -/
theorem physicalT3SourceWordRow_eq_liftPhaseFibre {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) (A : AdaptedInfraredCutoffData) (K : Raw)
    (w : HmsosSampledShellAbsoluteWord (torusFirstStepModePeriodLattice S) G.modes) :
    physicalT3SourceWordRow G A K w =
      ∑' z : hmsosSampledShell_projectRunningWord (torusFirstStepModePeriodLattice S) ⁻¹'
          {hmsosSampledFiniteMixed_toQuotientWord (torusFirstStepModePeriodLattice S) w},
        hmsosSampledFiniteMixed_liftPhase (G.flavorTwist (physicalNativeShellChart A)) z.val *
          ((z.val.1.val.factorial : ℂ)⁻¹ *
            K z.val.1.val (fun i => (z.val.2 i).1) (fun i => (z.val.2 i).2)) :=
  (physicalKernelGrid G A).sourceWordRow_eq_liftPhaseFibre K w

end TiltedIsing.Impl.RG.Packet3

