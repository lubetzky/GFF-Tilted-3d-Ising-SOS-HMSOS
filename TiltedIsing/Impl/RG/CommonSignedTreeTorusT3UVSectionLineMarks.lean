-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionNativeEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortBounds
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionSiteLimit
import Mathlib.Tactic

/-! # The marks at the selected lines of a short native history

The selected lines of a native field history of total length below a quarter of the systole join
two sites whose root-centred owners are at distance at most `2 (L - 1) < lambda / 2 - 2`. The
torus site covariance on such a pair is the sum over the period lattice of the signed images of the
plane lattice row, so its difference from the principal image of zero period is the sum over the
nonzero images, each at distance at least `lambda / 2 + 2`
(`physicalVacuumNativeSite_sub_principal_le_of_shortDisplacement`; the `physicalVacuumNativeSite_sub_principal_le_of_quarterSystole` is the case `B = lambda / 4`, and the
proofs follow the ones). The finite-section principal `fast + B K W^T` converges along the
sections to the plane lattice row (`vacuumPlanarSpatial_sectionSite_tendsto_of_memberReserves`), so
the difference between the torus covariance and the finite-section principal is eventually at most
the nonzero-image mass plus any prescribed error (Plan B).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Lozenge Transfer Weak51
open scoped Topology

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The nonprincipal images of a displacement of norm at most `B` pay `lambda - B` of the
period lattice. -/
theorem physicalVacuumNativeSiteImage_mass_le_of_shortDisplacement
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (x z : HexCoord)
    {a B : ℝ} (ha : 0 ≤ a)
    (hshort : let d := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z
      momentumNorm (d.1,d.2) ≤ B)
    (hf : Summable (fun d : HexCoord => firstIntegrationSpatialWeight a d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖)) :
    let f (γ : {γ : torusFirstStepModePeriodLattice T // γ ≠ 0}) :=
      ‖physicalVacuumNativeSiteImage S O j x z γ.val‖
    Summable f ∧ (∑' γ, f γ) ≤ Real.exp (-a * Real.sqrt (vacuumTreeSystole T - B)) *
      ∑' d : HexCoord, firstIntegrationSpatialWeight a d *
        ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖ := by
  apply physicalVacuumNativeSiteImage_mass_le_of_shortLift S O j x z ha _ hshort hf
  intro γ hγ
  let e := torusFirstStep_periodModeEquiv T
  let p := e.symm γ
  have hp : p ≠ 0 := by
    intro h
    apply hγ
    rw [← e.apply_symm_apply γ, ← show p = e.symm γ from rfl, h, map_zero]
  have hlen := (vacuumTreeSystole_spec T).2 p hp
  have hea : γ.val = torusFirstStepModeCoordinates p.val :=
    (congrArg Subtype.val (e.apply_symm_apply γ)).symm
  rw [show B + (vacuumTreeSystole T - B) = vacuumTreeSystole T by ring, hea]
  simpa [torusFirstStepModeCoordinates, momentumNorm, rgIntegerDisplacement] using hlen

/-- The signed difference of the full and principal covariances on a displacement of norm at most
`B` spends the nonprincipal image mass at distance `lambda - B`. -/
theorem physicalVacuumNativeSite_sub_principal_le_of_shortDisplacement
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (x z : HexCoord) (C : ℂ)
    {a B : ℝ} (ha : 0 ≤ a)
    (hshort : let d := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z
      momentumNorm (d.1,d.2) ≤ B)
    (hf : Summable (fun d : HexCoord => firstIntegrationSpatialWeight a d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖))
    (hC : HasSum (physicalVacuumNativeSiteImage S O j x z) C) :
    ‖C - physicalVacuumNativeSiteImage S O j x z 0‖ ≤
      Real.exp (-a * Real.sqrt (vacuumTreeSystole T - B)) *
        ∑' d : HexCoord, firstIntegrationSpatialWeight a d *
          ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖ := by
  let I (γ : torusFirstStepModePeriodLattice T) := physicalVacuumNativeSiteImage S O j x z γ
  let Z := {γ : torusFirstStepModePeriodLattice T // γ ≠ 0}
  have h := hC.summable.tsum_eq_add_tsum_ite 0
  rw [hC.tsum_eq] at h
  have he : (∑' γ : Z, I γ.val) = C - I 0 := by
    refine (tsum_subtype {γ | γ ≠ 0} I).trans ?_
    have hi (γ : torusFirstStepModePeriodLattice T) :
        Set.indicator {γ | γ ≠ 0} I γ = if γ = 0 then 0 else I γ := by
      by_cases hγ : γ = 0 <;> simp [Set.indicator, hγ]
    simp_rw [hi]
    exact (eq_sub_iff_add_eq').mpr h.symm
  have hm := physicalVacuumNativeSiteImage_mass_le_of_shortDisplacement S O j x z ha hshort hf
  change ‖C - I 0‖ ≤ _
  rw [← he]
  exact (norm_tsum_le_tsum_norm hm.1).trans hm.2

/-- The principal image of zero period is the product of the two endpoint gauges and the plane
lattice row at the displacement of the two lifts. -/
theorem physicalVacuumNativeSiteImage_zero_eq
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (w b : HexCoord) :
    physicalVacuumNativeSiteImage S O j w b 0 =
      torusFirstTreesWhiteSiteGauge y w * torusFirstTreesBlackSiteGauge y b *
        physicalVacuumNativeLatticeRow S.family S.member O j
          (torusFirstStepModeCoordinates w - torusFirstStepModeCoordinates b) := by
  simp [physicalVacuumNativeSiteImage]

/-- The norm of the displacement of two lifts in mode coordinates is the norm of the
displacement in the lattice coordinates. -/
theorem uvSection_modeNorm_eq (x z : HexCoord) :
    momentumNorm ((torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z).1,
      (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z).2) =
      momentumNorm (rgIntegerDisplacement (x - z)) := by
  simp only [momentumNorm, rgIntegerDisplacement, torusFirstStepModeCoordinates]
  congr 1
  simp
  ring

/-- Along any filter on which the entries of a family of principal matrices converge to the
principal images of zero period, the difference between the torus site covariance and the
principal matrix on a pair of lifts at distance at most `B` is eventually at most the
nonprincipal image mass at distance `lambda - B` plus any prescribed error, simultaneously for all
pairs of sites (there are finitely many). -/
theorem uvSection_lineMark_eventually_le
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (Cmat : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (lift : Fin (Fintype.card X[T]) → HexCoord)
    {a B : ℝ} (ha : 0 ≤ a)
    (hf : Summable (fun d : HexCoord => firstIntegrationSpatialWeight a d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖))
    (hC : ∀ i k, HasSum (physicalVacuumNativeSiteImage S O j (lift i) (lift k)) (Cmat i k))
    {ι : Type*} (l : Filter ι)
    (pr : ι → Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (hlim : ∀ i k, Tendsto (fun v => pr v i k) l
      (𝓝 (physicalVacuumNativeSiteImage S O j (lift i) (lift k) 0)))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ v in l, ∀ i k,
      momentumNorm (rgIntegerDisplacement (lift i - lift k)) ≤ B →
      ‖Cmat i k - pr v i k‖ ≤ Real.exp (-a * Real.sqrt (vacuumTreeSystole T - B)) *
        (∑' d : HexCoord, firstIntegrationSpatialWeight a d *
          ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖) + η := by
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro k
  have hnear : ∀ᶠ v in l, ‖pr v i k - physicalVacuumNativeSiteImage S O j (lift i) (lift k) 0‖ < η := by
    have := (Metric.tendsto_nhds.mp (hlim i k)) η hη
    filter_upwards [this] with v hv
    rwa [dist_eq_norm] at hv
  filter_upwards [hnear] with v hv hshort'
  have hshort : (let d := torusFirstStepModeCoordinates (lift i) -
      torusFirstStepModeCoordinates (lift k)
      momentumNorm (d.1,d.2) ≤ B) := by
    exact (uvSection_modeNorm_eq (lift i) (lift k)).le.trans hshort'
  have h1 := physicalVacuumNativeSite_sub_principal_le_of_shortDisplacement S O j (lift i) (lift k)
    (Cmat i k) ha hshort hf (hC i k)
  calc ‖Cmat i k - pr v i k‖
      = ‖(Cmat i k - physicalVacuumNativeSiteImage S O j (lift i) (lift k) 0) -
        (pr v i k - physicalVacuumNativeSiteImage S O j (lift i) (lift k) 0)‖ := by
        congr 1; ring
    _ ≤ ‖Cmat i k - physicalVacuumNativeSiteImage S O j (lift i) (lift k) 0‖ +
        ‖pr v i k - physicalVacuumNativeSiteImage S O j (lift i) (lift k) 0‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- The line marks of a history whose sites lie within a quarter of the systole minus one of the
root: for the root-centred owners, the torus site covariance differs from the principal matrix on
every such pair of sites by at most the nonprincipal image mass at distance `lambda / 2 + 2`
plus any prescribed error, eventually along the filter. -/
theorem uvSection_lineMark_eventually_le_of_ownerDist
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (root : HexCoord)
    (Cmat : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (hf : Summable (fun d : HexCoord => firstIntegrationSpatialWeight a d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖))
    (hC : ∀ i k, HasSum (physicalVacuumNativeSiteImage S O j
      (uvSectionOwners T root (rgBerezinCoordinateIndex T i))
      (uvSectionOwners T root (rgBerezinCoordinateIndex T k))) (Cmat i k))
    {ι : Type*} (l : Filter ι)
    (pr : ι → Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (hlim : ∀ i k, Tendsto (fun v => pr v i k) l
      (𝓝 (physicalVacuumNativeSiteImage S O j
        (uvSectionOwners T root (rgBerezinCoordinateIndex T i))
        (uvSectionOwners T root (rgBerezinCoordinateIndex T k)) 0)))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ v in l, ∀ i k,
      uvSectionOwnerDist T root (rgBerezinCoordinateIndex T i) ≤ vacuumTreeSystole T / 4 - 1 →
      uvSectionOwnerDist T root (rgBerezinCoordinateIndex T k) ≤ vacuumTreeSystole T / 4 - 1 →
      ‖Cmat i k - pr v i k‖ ≤ Real.exp (-a * Real.sqrt (vacuumTreeSystole T / 2 + 2)) *
        (∑' d : HexCoord, firstIntegrationSpatialWeight a d *
          ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖) + η := by
  have h := uvSection_lineMark_eventually_le S O j Cmat
    (fun i => uvSectionOwners T root (rgBerezinCoordinateIndex T i)) (B := vacuumTreeSystole T / 2 - 2)
    ha hf hC l pr hlim hη
  filter_upwards [h] with v hv i k hi hk
  have hd := uvSectionOwners_sub_norm_le (T := T) root (rgBerezinCoordinateIndex T i)
    (rgBerezinCoordinateIndex T k)
  have := hv i k (by linarith)
  rwa [show vacuumTreeSystole T - (vacuumTreeSystole T / 2 - 2) = vacuumTreeSystole T / 2 + 2 by
    ring] at this

/-- The finite-section principal matrix of the slotted comparison, built from the section site
matrices `site V`, converges entrywise to the principal image of zero period as soon as the site
matrices converge to the plane lattice row on the site coordinates `s` of the lifted vertices
(the conclusion of `vacuumPlanarSpatial_sectionSite_tendsto_of_memberReserves`). -/
theorem uvSection_principal_tendsto
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (root : HexCoord) {n : ℕ} (s : Fin n → Pt)
    (loc : HexVertex → Fin n)
    (hw : ∀ i, s (loc (whiteVertex (uvSectionOwners T root (rgBerezinCoordinateIndex T i)))) =
      torusFirstStepModeCoordinates (uvSectionOwners T root (rgBerezinCoordinateIndex T i)))
    (hb : ∀ i, s (loc (blackVertex (uvSectionOwners T root (rgBerezinCoordinateIndex T i)))) =
      torusFirstStepModeCoordinates (uvSectionOwners T root (rgBerezinCoordinateIndex T i)))
    (site : Finset Pt → Fin n → Fin n → ℂ)
    (hsite : ∀ u v, Tendsto (fun V : Finset Pt => site V u v) atTop
      (𝓝 (physicalVacuumNativeLatticeRow S.family S.member O j (s u - s v)))) (i k) :
    Tendsto (fun V : Finset Pt =>
      torusFirstTreesWhiteSiteGauge y (uvSectionOwners T root (rgBerezinCoordinateIndex T i)) *
        site V (loc (whiteVertex (uvSectionOwners T root (rgBerezinCoordinateIndex T i))))
          (loc (blackVertex (uvSectionOwners T root (rgBerezinCoordinateIndex T k)))) *
        torusFirstTreesBlackSiteGauge y (uvSectionOwners T root (rgBerezinCoordinateIndex T k)))
      atTop (𝓝 (physicalVacuumNativeSiteImage S O j
        (uvSectionOwners T root (rgBerezinCoordinateIndex T i))
        (uvSectionOwners T root (rgBerezinCoordinateIndex T k)) 0)) := by
  rw [physicalVacuumNativeSiteImage_zero_eq]
  have h := (hsite (loc (whiteVertex (uvSectionOwners T root (rgBerezinCoordinateIndex T i))))
    (loc (blackVertex (uvSectionOwners T root (rgBerezinCoordinateIndex T k))))).const_mul
    (torusFirstTreesWhiteSiteGauge y (uvSectionOwners T root (rgBerezinCoordinateIndex T i)))
  have h2 := h.mul_const (torusFirstTreesBlackSiteGauge y
    (uvSectionOwners T root (rgBerezinCoordinateIndex T k)))
  rw [hw i, hb k] at h2
  convert h2 using 2
  ring

/-- Line marks against the finite-section principal matrix
`gauge * site V * gauge` of the slotted comparison: eventually along the sections, for every pair
of sites within a quarter of the systole minus one of the root (in the root-centred owner
distance), the torus site covariance differs from the finite-section principal by at most the
nonprincipal image mass at distance `lambda / 2 + 2` plus any prescribed error. -/
theorem uvSection_lineMark_eventually_le_principal
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (root : HexCoord)
    (Cmat : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (hf : Summable (fun d : HexCoord => firstIntegrationSpatialWeight a d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖))
    (hC : ∀ i k, HasSum (physicalVacuumNativeSiteImage S O j
      (uvSectionOwners T root (rgBerezinCoordinateIndex T i))
      (uvSectionOwners T root (rgBerezinCoordinateIndex T k))) (Cmat i k))
    {n : ℕ} (s : Fin n → Pt) (loc : HexVertex → Fin n)
    (hw : ∀ i, s (loc (whiteVertex (uvSectionOwners T root (rgBerezinCoordinateIndex T i)))) =
      torusFirstStepModeCoordinates (uvSectionOwners T root (rgBerezinCoordinateIndex T i)))
    (hb : ∀ i, s (loc (blackVertex (uvSectionOwners T root (rgBerezinCoordinateIndex T i)))) =
      torusFirstStepModeCoordinates (uvSectionOwners T root (rgBerezinCoordinateIndex T i)))
    (site : Finset Pt → Fin n → Fin n → ℂ)
    (hsite : ∀ u v, Tendsto (fun V : Finset Pt => site V u v) atTop
      (𝓝 (physicalVacuumNativeLatticeRow S.family S.member O j (s u - s v))))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ V in (atTop : Filter (Finset Pt)), ∀ i k,
      uvSectionOwnerDist T root (rgBerezinCoordinateIndex T i) ≤ vacuumTreeSystole T / 4 - 1 →
      uvSectionOwnerDist T root (rgBerezinCoordinateIndex T k) ≤ vacuumTreeSystole T / 4 - 1 →
      ‖Cmat i k - (torusFirstTreesWhiteSiteGauge y
          (uvSectionOwners T root (rgBerezinCoordinateIndex T i)) *
        site V (loc (whiteVertex (uvSectionOwners T root (rgBerezinCoordinateIndex T i))))
          (loc (blackVertex (uvSectionOwners T root (rgBerezinCoordinateIndex T k)))) *
        torusFirstTreesBlackSiteGauge y
          (uvSectionOwners T root (rgBerezinCoordinateIndex T k)))‖ ≤
        Real.exp (-a * Real.sqrt (vacuumTreeSystole T / 2 + 2)) *
          (∑' d : HexCoord, firstIntegrationSpatialWeight a d *
            ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖) + η :=
  uvSection_lineMark_eventually_le_of_ownerDist S O j root Cmat ha hf hC atTop
    (fun V => Matrix.of fun i k =>
      torusFirstTreesWhiteSiteGauge y (uvSectionOwners T root (rgBerezinCoordinateIndex T i)) *
        site V (loc (whiteVertex (uvSectionOwners T root (rgBerezinCoordinateIndex T i))))
          (loc (blackVertex (uvSectionOwners T root (rgBerezinCoordinateIndex T k)))) *
        torusFirstTreesBlackSiteGauge y (uvSectionOwners T root (rgBerezinCoordinateIndex T k)))
    (fun i k => uvSection_principal_tendsto S O j root s loc hw hb site hsite i k) hη

end TiltedIsing.Impl.RG.Packet3
