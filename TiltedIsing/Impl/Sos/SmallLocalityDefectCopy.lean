-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityCarrier
public import TiltedIsing.Impl.Sos.SmallLocalityFamilyLift
public import TiltedIsing.Impl.Sos.ActualLayerQuotientInverse

public import TiltedIsing.Impl.Tetris.SortingIteration

/-! # Copying an actual planar defect to the periodic history carrier

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The reference of an inner defect is copied together with
that defect; it is not replaced by the original monotone reference.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The changed-fiber set of two physical quotient fields is saturated under
transverse periods, including the offset in the sorting coordinate. -/
theorem sosSmallLocality_quotient_pair_support_saturated
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (σ τ : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) :
    axisDefectSupport i (fun c => σ (QuotientAddGroup.mk c))
        (fun c => τ (QuotientAddGroup.mk c)) =
      axisSupportLift i ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
        axisDefectSupport i (fun c => σ (QuotientAddGroup.mk c))
          (fun c => τ (QuotientAddGroup.mk c))) := by
  rw [axisDefectSupport_eq_changedCube_image]
  ext v
  constructor
  · intro hv
    exact ⟨v, hv, rfl⟩
  · rintro ⟨w, ⟨c, hc, hcw⟩, hwv⟩
    obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hwv
    let δ := physicalPeriods n Θ₁ Θ₂ p
    have hv : axisPlanePoint i (c - δ) = v := by
      change axisProjection i (c - δ) = v
      rw [map_sub]
      have he : axisProjection i δ = w - v := hp
      rw [he]
      change axisPlanePoint i c - (w - v) = v
      rw [hcw]
      abel
    refine ⟨c - δ, ?_, hv⟩
    have he : (QuotientAddGroup.mk (c - δ) : Cube ⧸ physicalLattice n Θ₁ Θ₂) =
        QuotientAddGroup.mk c := QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-p, by
          dsimp [δ]
          rw [map_neg]
          abel⟩
    simpa only [Set.mem_setOf_eq, he] using hc

/-- A planar connected support projects to a connected quotient support. -/
theorem sosSmallLocality_connected_image (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (D : Set Square) (hD : SqStarConnected D) :
    AxisQuotientSqStarConnected i
      ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D) := by
  rintro q r ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have hp := hD hx hy
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hp hab ih =>
    exact (ih hab.1).tail ⟨⟨a, hab.1, rfl⟩, ⟨b, hab.2.1, rfl⟩,
      a, b, rfl, rfl, hab.2.2⟩

variable {n Θ₁ Θ₂ : ℕ+}

/-- A finite planar one-step candidate over an intermediate reference. The
actual changed fibers determine its support; no independent support label
can enlarge it. Localization and finiteness are supplied by the chosen sheet. -/
def SosLocalPlanarDefect (i : Fin 3)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S) :=
  {σ : LocalCopy.LiftedState
    (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
    (sosSmallLocality_surfaceSpin φ) S //
    tetris i σ.1 = τ.1 ∧ AntitoneIn 2 σ.1 ∧
      (axisDefectSupport i σ.1 τ.1).Nonempty ∧
      SqStarConnected (axisDefectSupport i σ.1 τ.1)}

/-- Copy a planar defect into the actual periodic defect structure. All its
source fields, including the finite tilted carrier and no-bubble condition,
are proved. The inner target is the copied intermediate. -/
def sosSmallLocality_copyDefect
    (i : Fin 3) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ c ∈ S, c + TiltedIsing.unitVec 2 ∈ T ∧ c - TiltedIsing.unitVec 2 ∈ T)
    (V : Set Square) (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (d : SosLocalPlanarDefect i φ S τ) :
    AxisTorusDefect n Θ₁ Θ₂ i
      (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c)) := by
  let π : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂ := QuotientAddGroup.mk
  let f := sosSmallLocality_surfaceSpin φ
  let σ := LocalCopy.copy π f S d.1
  let ρ := LocalCopy.copy π f S τ
  let D := axisDefectSupport i d.1.1 τ.1
  have hmono : AntitoneIn 2 (fun c => σ.1 (π c)) :=
    (sosSmallLocality_copy_antitone_iff n Θ₁ Θ₂ 2 f S T hST hT hnb
      ((sosSmallLocality_pullback_antitone_iff n Θ₁ Θ₂ f 2).mp hφ.2.2) d.1).mpr d.2.2.1
  let M := Classical.choose (sosSmallLocality_quotientState_periodic φ S hS σ)
  have hM := Classical.choose_spec (sosSmallLocality_quotientState_periodic φ S hS σ)
  have hends : HasFiberEnds i φ.1 :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) i
  have hφi : AntitoneIn i φ.1 := by
    fin_cases i
    · exact hφ.1
    · exact hφ.2.1
    · exact hφ.2.2
  have htetris : tetris i (fun c => σ.1 (π c)) = (fun c => ρ.1 (π c)) :=
    (sosSmallLocality_copy_sorting_pair_iff n Θ₁ Θ₂ i f S V hSV hV d.1 τ
      hends (sosSmallLocality_finiteChange_hasFiberEnds _ _ S hS d.1.2 i hends)
      (tetris_eq_self_of_antitone i φ.1 hends hφi)).mpr d.2.1
  have hsupp : axisDefectSupport i (fun c => σ.1 (π c)) (fun c => ρ.1 (π c)) =
      axisSupportLift i ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D) := by
    rw [sosSmallLocality_quotient_pair_support_saturated]
    rw [sosSmallLocality_copy_axisDefectSupport_pair n Θ₁ Θ₂ i f S (hT.mono hST) d.1 τ]
  exact ⟨fun c => σ.1 (π c),
    (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D,
    ⟨M, hM, axisAntitoneIn2_isBubbleFree n Θ₁ Θ₂ M _ hmono⟩,
    htetris, hsupp, sosSmallLocality_connected_image n Θ₁ Θ₂ i D d.2.2.2.2⟩

/-- Copying records precisely the projected actual changed-fiber support. -/
theorem sosSmallLocality_copyDefect_support
    (i : Fin 3) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ c ∈ S, c + TiltedIsing.unitVec 2 ∈ T ∧ c - TiltedIsing.unitVec 2 ∈ T)
    (V : Set Square) (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (d : SosLocalPlanarDefect i φ S τ) :
    (sosSmallLocality_copyDefect i φ hφ S T hS hST hT hnb V hSV hV τ d).support =
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
        axisDefectSupport i d.1.1 τ.1 := rfl

/-- No two different planar defect states acquire the same periodic encoding. -/
theorem sosSmallLocality_copyDefect_injective
    (i : Fin 3) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ c ∈ S, c + TiltedIsing.unitVec 2 ∈ T ∧ c - TiltedIsing.unitVec 2 ∈ T)
    (V : Set Square) (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S) :
    Function.Injective (sosSmallLocality_copyDefect i φ hφ S T hS hST hT hnb V hSV hV τ) := by
  intro d e he
  apply Subtype.ext
  apply (LocalCopy.equiv _ _ S (hT.mono hST)).injective
  apply Subtype.ext
  funext q
  obtain ⟨c, rfl⟩ := Quotient.exists_rep q
  exact congrFun (congrArg AxisTorusDefect.configuration he) c

end
end TiltedIsing.Impl.Sos
end
