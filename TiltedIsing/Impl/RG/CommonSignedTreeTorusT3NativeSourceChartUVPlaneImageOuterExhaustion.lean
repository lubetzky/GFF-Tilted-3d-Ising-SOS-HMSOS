-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneGridLimit
public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerChannel
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionSectorSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionAllocatedLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordSectionLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumExpandedCorrectedLimit

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldBareWindow
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Exhaust the bare field histories on their original site windows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Topology

private theorem tsum_windowImage_tendsto {X : Type*} {H : ℕ → Type*}
    (r : (Σ k, H k) → ℂ) (support : (Σ k, H k) → Finset X)
    (hAbs : Summable (fun x => ‖r x‖)) :
    Tendsto (fun W : Finset X => ∑' k : ℕ, ∑' x : {i : H k // support ⟨k,i⟩ ⊆ W},
      r ⟨k,x.val⟩) atTop (𝓝 (∑' k : ℕ, ∑' x : H k, r ⟨k,x⟩)) := by
  classical
  let trunc (W : Finset X) (x : Σ k, H k) := if support x ⊆ W then r x else 0
  have hTrunc (W : Finset X) (x : Σ k, H k) : ‖trunc W x‖ ≤ ‖r x‖ := by
    dsimp only [trunc]
    split_ifs
    · exact le_rfl
    · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg _)
  have hBare : Tendsto (fun W : Finset X => ∑' x, trunc W x) atTop (𝓝 (∑' x, r x)) := by
    apply tendsto_tsum_of_dominated_convergence hAbs
    · intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (support x)] with W hW
      exact (ite_eq_left hW).symm
    · exact Eventually.of_forall hTrunc
  rw [← hAbs.of_norm.tsum_sigma]
  apply hBare.congr (fun W => ?_)
  rw [(hAbs.of_nonneg_of_le (fun _ => norm_nonneg _) (hTrunc W)).of_norm.tsum_sigma]
  apply tsum_congr
  intro k
  let S : Set (H k) := {i | support ⟨k,i⟩ ⊆ W}
  let f (x : H k) := r ⟨k,x⟩
  calc
    _ = ∑' x : H k, S.indicator f x := by
      apply tsum_congr
      intro x
      by_cases hx : support ⟨k,x⟩ ⊆ W <;> simp [trunc, S, f, Set.indicator, hx]
    _ = _ := (tsum_subtype S f).symm

private theorem correctedGrid_coord_tendsto_of_imageMass
    (O : AdaptedInfraredCutoffData) {n : ℕ} (grid : GridModes n)
    (P : Algebra n →ₐ[ℂ] Algebra n) (I : Finset (Fin (2*n)))
    (word : SourceWord) (Uwin : Finset HexVertex → SourceWord → Raw) (U E : SourceWord → Raw)
    {κ s Ci Cg Cp ρ : ℝ}
    (ctl : SourceMergerRowBounds
      (sourceRGRescaledPairing (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) s)
      κ s Ci Cg Cp) (hρ : 0 < ρ) :
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let read (K : SourceWord → Raw) :=
      (monomialBasis n).coord I (P (grid.source 0 (K word)))
    (∀ (v : Pt) w n a z,
      ‖E (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun i => z i+v)‖ =
        ‖E w n a z‖) →
    (∀ {m : ℕ} (typ : Fin m → Fin 3), Summable (correctionSectorRow E typ κ ρ s)) →
    (∀ W w n a x, ‖Uwin W w n a x‖ ≤ ‖E w n a x‖) →
    (∀ w n a x, Tendsto (fun W => Uwin W w n a x) atTop (𝓝 (U w n a x))) →
    (∀ k (a : Fin (k+2) → JetLeg),
      Summable (fun u : (Fin (k+2) → Pt) × OrderedFieldRoot =>
        vacuumPlanarCorrectionRootEnvelope gc E word (k+2) a u.1 u.2)) →
    Tendsto (fun W => read (physicalNativeUVBulkSource O (Uwin W))) atTop
      (𝓝 (read (physicalNativeUVBulkSource O U))) := by
  intro gc read hE hSector hWin hLim hRoot
  have hU w n a x : ‖U w n a x‖ ≤ ‖E w n a x‖ :=
    le_of_tendsto (hLim w n a x).norm (Eventually.of_forall (fun W => hWin W w n a x))
  let B := vacuumPlanarCorrectedCoefficientEnvelope gc E
  have hRootAt (k : ℕ) (a : Fin (k+2) → JetLeg) (u : Fin (k+2) → Pt) :
      Summable (vacuumPlanarCorrectionRootEnvelope gc E word (k+2) a u) :=
    (hRoot k a).comp_injective (i := fun i => (u,i)) (fun _ _ h => congrArg Prod.snd h)
  have hRows (k : ℕ) (a : Fin (k+2) → JetLeg) (u : Fin (k+2) → Pt) :=
    allWord_correctedInput_tendsto_of_rootEnvelope ctl hρ Uwin U E hE hSector hWin hU hLim
      word k a u (hRootAt k a u)
  have hGrid := allWord_gridSource_tendsto_of_coefficientMass grid 0 P
    (fun W => physicalNativeUVBulkSource O (Uwin W)) (physicalNativeUVBulkSource O U) (fun _ : Unit => word) I
    (fun n a u => ‖B word n a u.2‖) (by
      intro n a hn
      obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
      have h := ((hRoot k a).prod).comp_injective
        (i := fun u : Unit × (Fin (k+2) → Pt) => u.2)
        (fun a b h => Prod.ext (Subsingleton.elim a.1 b.1) h)
      apply h.congr
      intro u
      change _ = ‖((∑' i, vacuumPlanarCorrectionRootEnvelope gc E word (k+2) a u.2 i : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (tsum_nonneg (vacuumPlanarCorrectionRootEnvelope_nonneg gc E word _ a u.2))]
      rfl) (by
      intro V n a u hn
      obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
      exact (hRows k a u.2).1 V) (by
      intro n a u hn
      obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
      exact (hRows k a u.2).2)
  simpa only [read, tsum_fintype, Fintype.sum_unique] using hGrid

private theorem tsum_filteredWindow_tendsto {X : Type*} {H : ℕ → Type*}
    (r : (Σ k, H k) → ℂ) (support : (Σ k, H k) → Finset X)
    (keep : (Σ k, H k) → Prop) (hAbs : Summable (fun x => ‖r x‖)) :
    let B k := {x : H k // keep ⟨k,x⟩}
    Tendsto (fun W : Finset X => ∑' k : ℕ, ∑' x : {i : B k // support ⟨k,i.val⟩ ⊆ W},
      r ⟨k,x.val.val⟩) atTop (𝓝 (∑' k : ℕ, ∑' x : B k, r ⟨k,x.val⟩)) := by
  intro B
  let incl (x : Σ k, B k) : Σ k, H k := ⟨x.1,x.2.val⟩
  have hIncl : Function.Injective incl := by
    rintro ⟨k,x⟩ ⟨l,y⟩ h
    obtain ⟨hkl,hxy⟩ := Sigma.mk.inj_iff.mp h
    change k = l at hkl
    subst l
    exact congrArg (Sigma.mk k) (Subtype.val_injective (eq_of_heq hxy))
  exact tsum_windowImage_tendsto (r ∘ incl) (support ∘ incl) (hAbs.comp_injective hIncl)

/-- Once the signed identification holds on the primitive windows,
the two dominated limits identify the original bare sum with the actual
ordered UV correction on the grid at a prescribed relative image. -/
theorem allWord_gridUVCorrection_eq_bareImage_of_windowComparison
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (I : Finset (Fin (2*G.modes)))
    (γ : Fin m → rgPeriodLattice T.basis)
    (Uwin : Finset HexVertex → SourceWord → Raw) (U E : SourceWord → Raw)
    {κ s Ci Cg Cp ρ : ℝ}
    (ctl : SourceMergerRowBounds
      (sourceRGRescaledPairing (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) s)
      κ s Ci Cg Cp) (hρ : 0 < ρ) :
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let word := List.ofFn (vacuumLiftedSourceEdge T e γ)
    let A := movingNativeChart O
    let P := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 0)
    let read (K : SourceWord → Raw) :=
      (monomialBasis G.modes).coord I (P ((physicalKernelGrid G A).source 0 (K word)))
    let H (k : ℕ) := Σ owner : Fin (m+1) → Fin (k+1),
      Σ p : VacuumPlanarTuple T e owner, PhysicalFieldBarePlanarHistory p.val.1 G.modes
    let row (x : Σ k, H k) :=
      physicalFieldBarePlanarCutoffRow D β ξ w G S O e x.2.1 x.2.2.1 x.2.2.2 0 I
    let Hγ (k : ℕ) := {x : H k // x.2.1.val.2 = γ}
    (∀ (v : Pt) w n a z,
      ‖E (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun i => z i+v)‖ =
        ‖E w n a z‖) →
    (∀ {m : ℕ} (typ : Fin m → Fin 3), Summable (correctionSectorRow E typ κ ρ s)) →
    (∀ W w n a x, ‖Uwin W w n a x‖ ≤ ‖E w n a x‖) →
    (∀ w n a x, Tendsto (fun W => Uwin W w n a x) atTop (𝓝 (U w n a x))) →
    (∀ k (a : Fin (k+2) → JetLeg),
      Summable (fun u : (Fin (k+2) → Pt) × OrderedFieldRoot =>
        vacuumPlanarCorrectionRootEnvelope gc E word (k+2) a u.1 u.2)) →
    Summable (fun x => ‖row x‖) →
    (∀ᶠ W in atTop, read (physicalNativeUVBulkSource O (Uwin W)) =
      ∑' k : ℕ, ∑' x : {i : Hγ k //
        Finset.univ.biUnion (fun v => (i.val.2.1.val.1 v).support) ⊆ W}, row ⟨k,x.val.val⟩) →
    read (physicalNativeUVBulkSource O U) = ∑' k : ℕ, ∑' x : Hγ k, row ⟨k,x.val⟩ := by
  intro gc word A P read H row Hγ hE hSector hWin hLim hRoot hMass hRead
  have hGrid : Tendsto (fun W => read (physicalNativeUVBulkSource O (Uwin W))) atTop
      (𝓝 (read (physicalNativeUVBulkSource O U))) :=
    correctedGrid_coord_tendsto_of_imageMass O (physicalKernelGrid G A) P I
      word Uwin U E ctl hρ hE hSector hWin hLim hRoot
  have hBare := tsum_filteredWindow_tendsto row
    (fun x => Finset.univ.biUnion (fun v => (x.2.2.1.val.1 v).support))
    (fun x => x.2.2.1.val.2 = γ) hMass
  apply tendsto_nhds_unique hGrid
  apply hBare.congr'
  filter_upwards [hRead] with W hW
  exact hW.symm

end TiltedIsing.Impl.RG.Packet3
