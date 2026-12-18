-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainSigned
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCompensatorEntries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionSiteLimit
import Mathlib.Tactic

/-! # The physical entries of the white two-link reciprocal term -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Transfer

private theorem compensatorJet_injective :
    Function.Injective (fun t : Option (Fin 2) => t.elim JetMultiIndex.zero JetMultiIndex.unit) := by
  decide

private theorem compensatorBlack_injective : Function.Injective jetBlackLabel := by
  decide

/-- The finite-section compensator entry on an original onsite
black-white pair is the coefficient of that same localized plane word. -/
theorem physicalT3_windowCompensator_apply_onsite
    {m : ℕ} (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (x : V) (w : Fin 2) (t : Option (Fin 2)) :
    let j := t.elim JetMultiIndex.zero JetMultiIndex.unit
    vacuumPlanarSpatial_windowCompensator P V ix
      (ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x))
      (ix.symm ((jetWhiteLabel w, j), x)) =
    (JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)).value 2
      ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w, j)] ![x.val,x.val] := by
  intro j
  have hentry (s : Fin 2 × Option (Fin 2)) (u : V) :
      (ix.symm ((jetBlackLabel s.1, JetMultiIndex.zero), u) =
        ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x) ∧
       ix.symm ((jetWhiteLabel s.1, s.2.elim JetMultiIndex.zero JetMultiIndex.unit), u) =
        ix.symm ((jetWhiteLabel w, j), x)) ↔ s = (w,t) ∧ u = x := by
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hb, _⟩, hu⟩, ⟨⟨_, ht⟩, _⟩⟩
      exact ⟨Prod.ext (compensatorBlack_injective hb) (compensatorJet_injective ht), hu⟩
    · rintro ⟨rfl, rfl⟩
      simp [j]
  have hJ : vacuumPlanarSpatial_windowCompensator P V ix
      (ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x))
      (ix.symm ((jetWhiteLabel w, j), x)) = lastMode_compensatingJetCoefficient P w t := by
    simp only [vacuumPlanarSpatial_windowCompensator, Matrix.sum_apply, Matrix.single_apply, hentry]
    simp [ite_and]
  rw [hJ, vacuumPlanarSpatial_compensatingJet_matrixEntry]
  simp [j, compensatorJet_injective.eq_iff]

/-- A term of the second white finite-section reciprocal uses the same
two cutoff-zero plane covariances and the same two ordered onsite
quadratics as the correction group. The section contains both
compensator sites and the original white site. -/
theorem physicalT3_whiteNeumann_twoLink_siteTerm {m : ℕ}
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (w : Fin 2)
    (a b y : V) (η θ : Option (Fin 2)) :
    let j := η.elim JetMultiIndex.zero JetMultiIndex.unit
    let k := θ.elim JetMultiIndex.zero JetMultiIndex.unit
    let g := (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let M := vacuumPlanarSpatial_windowCompensator P V ix
    let B (x : V) := ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x)
    let W (x : V) (l : JetMultiIndex) := ix.symm ((jetWhiteLabel w, l), x)
    let Q := JetKernel.localize O.shell.p P.s0.val (coefficientRgCompensatingJet P.y)
    (C (B a) (W y JetMultiIndex.zero) * M (B a) (W a j)) *
      (C (B b) (W a j) * M (B b) (W b k)) =
    (g ((jetBlackLabel w, JetMultiIndex.zero),a.val) ((jetWhiteLabel w, JetMultiIndex.zero),y.val) *
      Q.value 2 ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w, j)] ![a.val,a.val]) *
    (g ((jetBlackLabel w, JetMultiIndex.zero),b.val) ((jetWhiteLabel w, j),a.val) *
      Q.value 2 ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w, k)] ![b.val,b.val]) := by
  intro j k g C M B W Q
  have ha : M (B a) (W a j) =
      Q.value 2 ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w, j)] ![a.val,a.val] :=
    physicalT3_windowCompensator_apply_onsite P O.shell.p V ix a w η
  have hb : M (B b) (W b k) =
      Q.value 2 ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w, k)] ![b.val,b.val] :=
    physicalT3_windowCompensator_apply_onsite P O.shell.p V ix b w θ
  rw [ha, hb]
  simp only [C, B, W, g, vacuumPlanarSpatial_sectionCutoffMatrix, Equiv.apply_symm_apply]

/-- On the physical section, the white chain's signed production sum
is the corresponding term of the second reciprocal coefficient. The
three untouched primitive slots and the original upper test are held
fixed across all labelled orders. -/
theorem physicalT3_whiteNeumann_twoLink_sum_on_cut [LinearOrder FieldOccurrence] {m : ℕ}
    (F : PhysicalT3PlanePrefixCutoff)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (w : Fin 2)
    (a b y : V) (η θ : Option (Fin 2))
    (r₀ r₂ r₃ : JetLeg × Pt) (K : Finset FieldOccurrence → ℂ) (test u z : ℂ) :
    let j := η.elim JetMultiIndex.zero JetMultiIndex.unit
    let k := θ.elim JetMultiIndex.zero JetMultiIndex.unit
    let A (x : V) := ((jetBlackLabel w, JetMultiIndex.zero), x.val)
    let W (x : V) (l : JetMultiIndex) := ((jetWhiteLabel w, l), x.val)
    let full : Fin 8 → JetLeg × Pt :=
      ![A a, A b, W y JetMultiIndex.zero, W a j, r₀, W b k, r₂, r₃]
    let primitive : Fin 4 → JetLeg × Pt := ![r₀, W y JetMultiIndex.zero, r₂, r₃]
    let g := (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
    let Q := JetKernel.localize O.shell.p P.s0.val (coefficientRgCompensatingJet P.y)
    let R := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K O.shell.p)
    let U : SourceWord → Raw := fun _ n α x =>
      (if n = 4 then u * R n α x else 0) + (if n = 2 then z * Q.value n α x else 0)
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let M := vacuumPlanarSpatial_windowCompensator P V ix
    let ib (x : V) := ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x)
    let iw (x : V) (l : JetMultiIndex) := ix.symm ((jetWhiteLabel w, l), x)
    let term := (C (ib a) (iw y JetMultiIndex.zero) * M (ib a) (iw a j)) *
      (C (ib b) (iw a j) * M (ib b) (iw b k))
    ∃ G : PhysicalT3PlanePrefixCutoff,
      F.correction.branch ⊆ G.correction.branch ∧
      (∀ q, F.correction.internal q ⊆ G.correction.internal q) ∧
      ∃ f : WhiteTwoCompensatorOrder ↪ WhiteTwoCompensatorBranchAddress G.correction,
        (∀ i, (f i).Labels i) ∧
        (∑ i, (f i).weight g U full test) =
          u * z^2 * (R 4 (Prod.fst ∘ primitive) (Prod.snd ∘ primitive) * term * test) := by
  intro j k A W full primitive g Q R U C M ib iw term
  have hB (i : Fin 8) (hi : i.val < 2) : (full i).1.1.val % 2 = 0 := by
    fin_cases i <;> simp [full, A, jetBlackLabel] at hi ⊢
  have hW (i : Fin 8) (h₁ : 2 ≤ i.val) (h₂ : i.val < 4) : (full i).1.1.val % 2 ≠ 0 := by
    fin_cases i <;> simp [full, W, jetWhiteLabel] at h₁ h₂ ⊢
  obtain ⟨G, hBranch, hInternal, f, hf, hsum⟩ :=
    physicalT3_whiteTwoCompensatorOrbit_sum_on_cut F full hB hW g K Q test u z
  refine ⟨G, hBranch, hInternal, f, fun i => (hf i).2.1, ?_⟩
  rw [hsum]
  have hp : full ∘ whiteTwoCompensatorBase ∘ Fin.castAdd 4 = primitive := by
    funext i
    fin_cases i <;> rfl
  have ha : full ∘ whiteTwoCompensatorBase ∘ Fin.natAdd 4 ∘ Fin.castAdd 2 =
      (![A a, W a j] : Fin 2 → JetLeg × Pt) := by
    funext i
    fin_cases i <;> rfl
  have hb : full ∘ whiteTwoCompensatorBase ∘ Fin.natAdd 4 ∘ Fin.natAdd 2 =
      (![A b, W b k] : Fin 2 → JetLeg × Pt) := by
    funext i
    fin_cases i <;> rfl
  have hterm : term =
      (g (A a) (W y JetMultiIndex.zero) *
        Q.value 2 (Prod.fst ∘ ![A a,W a j]) (Prod.snd ∘ ![A a,W a j])) *
      (g (A b) (W a j) *
        Q.value 2 (Prod.fst ∘ ![A b,W b k]) (Prod.snd ∘ ![A b,W b k])) := by
    have hα (x : V) (l : JetMultiIndex) :
        Prod.fst ∘ ![A x, W x l] = ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w, l)] := by
      funext i
      fin_cases i <;> rfl
    have hx (x : V) (l : JetMultiIndex) :
        Prod.snd ∘ ![A x, W x l] = ![x.val,x.val] := by
      funext i
      fin_cases i <;> rfl
    simp only [hα, hx]
    exact physicalT3_whiteNeumann_twoLink_siteTerm P O V ix w a b y η θ
  rw [hp, ha, hb, hterm]
  change u * z^2 * (g (A a) (W y JetMultiIndex.zero) * g (A b) (W a j) *
    R 4 (Prod.fst ∘ primitive) (Prod.snd ∘ primitive) * _ * _ * test) = _
  ring

end TiltedIsing.Impl.RG.Packet3
