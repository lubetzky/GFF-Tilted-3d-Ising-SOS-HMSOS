-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourDeterminant
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopPinnedPlacement
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSelectedWick
import Mathlib.Tactic

/-! # Restoring the actual rooted readout at fixed degrees

The weighted raw sum is over an output probe and a datum at fixed
incoming degrees. Their image in complete-word coordinates is
exactly the set whose ordered selected word is a probe.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- The full readout word at a fixed tuple of incoming degrees. -/
noncomputable def planeTopContourRestore {s m : ℕ} {degree : Fin s → ℕ} {ι : Type*}
    (probe : ι → Fin (2 * (m + 1)) → Leg)
    (i : ι × {D : PlaneWickDatum s m // D.degree = degree}) :
    PlaneTopContourDatum degree m :=
  let v := planeTopWickDatumFixedDegreeEquiv degree i.2
  ⟨planeDatumLeg ⟨degree, v.1, v.2⟩ (probe i.1), v.1⟩

/-- The original probe is exactly the retained output of the
complete restored word. -/
theorem planeTopContourRestore_output {s m : ℕ} {degree : Fin s → ℕ} {ι : Type*}
    (probe : ι → Fin (2 * (m + 1)) → Leg)
    (i : ι × {D : PlaneWickDatum s m // D.degree = degree}) :
    planeTopContourOutput (planeTopContourRestore probe i) = probe i.1 := by
  funext j
  let v := planeTopWickDatumFixedDegreeEquiv degree i.2
  exact planeDatumLeg_external ⟨degree, v.1, v.2⟩ (probe i.1) j

/-- The original raw Wick datum is recovered by reading the restored
word on the selected and the fast slots. -/
theorem planeTopContourRestore_wick {s m : ℕ} {degree : Fin s → ℕ} {ι : Type*}
    (probe : ι → Fin (2 * (m + 1)) → Leg)
    (i : ι × {D : PlaneWickDatum s m // D.degree = degree}) :
    planeTopContourWick (planeTopContourRestore probe i) = i.2.val := by
  obtain ⟨x, ⟨⟨d, e, v⟩, hd⟩⟩ := i
  change d = degree at hd
  subst d
  change (⟨degree, e, _⟩ : PlaneWickDatum s m) = ⟨degree, e, v⟩
  congr 1
  funext b
  exact planeDatumLeg_internal ⟨degree, e, v⟩ (probe x) b

/-- Each complete restored word of the readout has a unique probe
and raw datum when the probe parametrization is injective. -/
theorem planeTopContourRestore_injective {s m : ℕ} {degree : Fin s → ℕ} {ι : Type*}
    (probe : ι → Fin (2 * (m + 1)) → Leg) (hp : Function.Injective probe) :
    Function.Injective (planeTopContourRestore (degree := degree) probe) := by
  intro x y h
  apply Prod.ext
  · apply hp
    simpa only [planeTopContourRestore_output] using congrArg planeTopContourOutput h
  · apply Subtype.ext
    simpa only [planeTopContourRestore_wick] using congrArg planeTopContourWick h

/-- Characterize the restored-word support by an allowed external
probe, with all original slot multiplicities retained. -/
theorem planeTopContourRestore_mem_range {s m : ℕ} {degree : Fin s → ℕ} {ι : Type*}
    (probe : ι → Fin (2 * (m + 1)) → Leg) (q : PlaneTopContourDatum degree m) :
    q ∈ Set.range (planeTopContourRestore probe) ↔
      planeTopContourOutput q ∈ Set.range probe := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, (planeTopContourRestore_output probe i).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨(x, ⟨planeTopContourWick q, rfl⟩), ?_⟩
    refine Prod.ext ?_ rfl
    change planeDatumLeg (planeTopContourWick q) (probe x) = q.1
    rw [hx, planeTopContourWick_restore]

/-- A signed coefficient supported on an allowed probe is exactly
the original sum over probes and fixed-degree Wick data. -/
theorem planeTopContourRestore_tsum_of_supported {s m : ℕ} {degree : Fin s → ℕ}
    {ι : Type*} (probe : ι → Fin (2 * (m + 1)) → Leg) (hp : Function.Injective probe)
    (F : PlaneTopContourDatum degree m → ℂ)
    (hf : ∀ q, planeTopContourOutput q ∉ Set.range probe → F q = 0) :
    (∑' q, F q) = ∑' i, F (planeTopContourRestore probe i) := by
  have hs : Function.support F ⊆ Set.range (planeTopContourRestore probe) := by
    intro q hq
    rw [planeTopContourRestore_mem_range]
    by_contra h
    exact hq (hf q h)
  calc
    _ = ∑' q : Set.range (planeTopContourRestore probe), F q.val :=
      (tsum_subtype_eq_of_support_subset hs).symm
    _ = _ := ((Equiv.ofInjective _ (planeTopContourRestore_injective probe hp)).tsum_eq _).symm

/-- A fixed incoming sector of the actual readout is the canonical
signed contour sum, with the activity product and the external
factorial explicitly retained. The per-vertex activity identity
also permits evaluating the two sextic orientations separately. -/
theorem planeTopContourReadout_hasSum_of_summable {s m : ℕ} {degree : Fin (s + 1) → ℕ}
    {ι : Type*} (C : Leg → Leg → ℂ) (hskew : ∀ a b, C a b = -C b a)
    (prepared : PlaneKernel) (offset : PlaneSlot degree → Position)
    (hinj : ∀ i, Function.Injective (fun b => offset ⟨i, b⟩))
    (activity : Fin (s + 1) → ℂ)
    (hbare : ∀ (i : Fin (s + 1)) (v : Fin (2 * (degree i + 1)) → Leg),
      prepared (degree i) v * (∏ j, fermiPhase (v j).2 (v j).1) =
        activity i * planeTopRestoredBareContour (fun b => offset ⟨i, b⟩) 0 v)
    (hdegree : 2 * (m + 1) < (planeSlots degree).length)
    (probe : ι → Fin (2 * (m + 1)) → Leg) (hp : Function.Injective probe)
    (rawWeight : ι → ℂ) (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hweight : ∀ x, rawWeight x * (∏ j, (fermiPhase (probe x j).2 (probe x j).1)⁻¹) =
      weight (probe x))
    (hout : ∀ w, w ∉ Set.range probe → weight w = 0)
    (hs : Summable (fun q : PlaneTopContourDatum degree m =>
      planeTopContourTerm C offset weight (fun _ => 1) q)) :
    HasSum (fun i : ι × {D : PlaneWickDatum (s + 1) m // D.degree = degree} =>
      rawWeight i.1 * planeWickTerm C prepared (probe i.1) i.2.val)
      (((2 * (m + 1)).factorial : ℂ)⁻¹ * (∏ j, activity j) *
        ∑' q : PlaneTopContourDatum degree m, planeTopContourTerm C offset weight (fun _ => 1) q) := by
  let F (q : PlaneTopContourDatum degree m) :=
    let w := planeTopContourOutput q
    let D := planeTopContourWick q
    weight w * (planeExternalSign D * planeConnectedPfaffian C D w) *
      ∏ i, planeTopRestoredBareContour (fun b => offset ⟨i, b⟩) 0 (fun b => q.1 ⟨i, b⟩)
  have hF := planeTopContourRestore_tsum_of_supported probe hp F
    (fun q hq => by simp only [F, hout _ hq, zero_mul])
  have hexpand := planeTopRestoredBareContour_tsum_of_summable C hskew offset hinj weight hs
  change (∑' q, F q) = _ at hexpand
  have hrows (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))) :
      Summable (planeTopContourTerm C offset weight σ) := by
    let E := planeTopContourPermute (m := m) (Equiv.sigmaCongrRight σ)
    exact (E.summable_iff.mpr hs).congr
      (fun q => (planeTopContourTerm_permute C hskew offset weight σ q).symm)
  have hsum : Summable F := by
    have h := (summable_sum (s := Finset.univ) (fun σ _ => hrows σ)).mul_left
      (∏ i, ((2 * (degree i + 1)).factorial : ℂ)⁻¹)
    exact h.congr (fun q => (planeTopContourTerm_eq_determinants C offset hinj weight q).symm)
  let A := ((2 * (m + 1)).factorial : ℂ)⁻¹ * (∏ j, activity j)
  have hterm (i : ι × {D : PlaneWickDatum (s + 1) m // D.degree = degree}) :
      rawWeight i.1 * planeWickTerm C prepared (probe i.1) i.2.val =
        A * F (planeTopContourRestore probe i) := by
    revert i
    rintro ⟨x, ⟨⟨d, e, v⟩, hd⟩⟩
    change d = degree at hd
    subst d
    let D : PlaneWickDatum (s + 1) m := ⟨degree, e, v⟩
    let q := planeTopContourRestore probe (x, ⟨D, rfl⟩)
    have hw : planeTopContourOutput q = probe x := planeTopContourRestore_output probe _
    have hD : planeTopContourWick q = D := planeTopContourRestore_wick probe _
    have hword : planeDatumLeg D (probe x) = q.1 := rfl
    have hv (i : Fin (s + 1)) :
        prepared (degree i) (fun b => planeDatumLeg D (probe x) ⟨i, b⟩) *
          (∏ b : Fin (2 * (degree i + 1)),
            fermiPhase (planeDatumLeg D (probe x) ⟨i, b⟩).2
              (planeDatumLeg D (probe x) ⟨i, b⟩).1) =
        activity i * planeTopRestoredBareContour (fun b => offset ⟨i, b⟩) 0 (fun b => q.1 ⟨i, b⟩) := by
      rw [hword]
      apply hbare
    have hnotEmpty : ¬ (planeInternalSlots D).isEmpty := by
      intro hh
      have hlen := (planeSlots_perm_selected D).length_eq
      rw [List.isEmpty_iff_length_eq_zero] at hh
      simp only [List.length_append, List.length_ofFn, hh, add_zero] at hlen
      exact (Nat.ne_of_lt hdegree) hlen.symm
    have hprod :
        (∏ i : Fin (s + 1), prepared (D.degree i) (fun b => planeDatumLeg D (probe x) ⟨i, b⟩) *
          ∏ b : Fin (2 * (D.degree i + 1)), fermiPhase
            (planeDatumLeg D (probe x) ⟨i, b⟩).2 (planeDatumLeg D (probe x) ⟨i, b⟩).1) =
        (∏ i, activity i) *
          ∏ i, planeTopRestoredBareContour (fun b => offset ⟨i, b⟩) 0 (fun b => q.1 ⟨i, b⟩) := by
      calc
        _ = ∏ i, activity i * planeTopRestoredBareContour
            (fun b => offset ⟨i, b⟩) 0 (fun b => q.1 ⟨i, b⟩) :=
          Finset.prod_congr rfl (fun i _ => hv i)
        _ = _ := Finset.prod_mul_distrib
    change rawWeight x * planeWickTerm C prepared (probe x) D = _ * F q
    dsimp only [F]
    rw [hw, hD, planeWickTerm, ite_eq_right hnotEmpty, hprod]
    rw [← hweight x]
    ring
  have hi := ((hsum.comp_injective (planeTopContourRestore_injective probe hp)).mul_left A).hasSum
  rw [tsum_mul_left] at hi
  change HasSum (fun i => A * F (planeTopContourRestore probe i))
    (A * ∑' i, F (planeTopContourRestore probe i)) at hi
  rw [← hF, hexpand] at hi
  exact hi.congr_fun hterm

end TiltedIsing.Impl.Reference.GMT17Native
