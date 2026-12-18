-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceGroundStateCount
public import TiltedIsing.Impl.Transfer.PhysicalSosMatchingFibers
public import TiltedIsing.Impl.Transfer.RootingVolumeAggregate
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityKernel

/-! # Ground-state count by the common SOS volume strip

The zero-excess restriction and matching count in
`prop:physical-interface-law#ground-state-count`,
the proof of Proposition 6.19 [`prop:physical-interface-law`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

abbrev PhysicalSosMonotoneRoot (n Θ₁ Θ₂ : ℕ+) :=
  {S : PhysicalSosRoot n Θ₁ Θ₂ // physicalSosMonotone S.1}

abbrev PhysicalSosMonotoneWindow (n Θ₁ Θ₂ : ℕ+) (L : ℤ) :=
  {S : ChargeWindow (fun H : PhysicalSosHeightClass n Θ₁ Θ₂ =>
    physicalHmsosVolume n H.1) L // physicalSosMonotone S.1.1}

private theorem physicalSosMonotone_translate {n Θ₁ Θ₂ : ℕ+}
    {H : ℤ × ℤ → ℤ} (hH : physicalSosMonotone H) (v : ℤ × ℤ × ℤ) :
    physicalSosMonotone (physicalHmsosTranslate v H) := by
  rcases hH with ⟨h₁,h₂⟩
  constructor
  · intro x
    change H ((x.1+1)-v.1,x.2-v.2.1)+v.2.2 ≤
      H (x.1-v.1,x.2-v.2.1)+v.2.2
    have hx : (x.1+1)-v.1 = (x.1-v.1)+1 := by omega
    rw [hx]
    exact add_le_add (h₁ (x.1-v.1,x.2-v.2.1)) (le_refl v.2.2)
  · intro x
    change H (x.1-v.1,(x.2+1)-v.2.1)+v.2.2 ≤
      H (x.1-v.1,x.2-v.2.1)+v.2.2
    have hx : (x.2+1)-v.2.1 = (x.2-v.2.1)+1 := by omega
    rw [hx]
    exact add_le_add (h₂ (x.1-v.1,x.2-v.2.1)) (le_refl v.2.2)

private theorem physicalSosMonotone_sortingFixed {n Θ₁ Θ₂ : ℕ+}
    (H : ℤ × ℤ → ℤ) (hH : H ∈ fGamma n Θ₁ Θ₂)
    (hmono : physicalSosMonotone H) :
    physicalSosFinalHeight H = H := by
  obtain ⟨K,hK⟩ := SosSorting.physicalSosSlab n Θ₁ Θ₂ H hH
  let σ := occupiedCubeConfiguration H
  have hends i : HasFiberEnds i σ := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K σ hK i
  have hanti0 : AntitoneIn 0 σ := by
    intro c
    change decide (c.2.2 < H (c.1+1,c.2.1)) ≤
      decide (c.2.2 < H (c.1,c.2.1))
    by_cases hz : c.2.2 < H (c.1+1,c.2.1)
    · have hz' : c.2.2 < H (c.1,c.2.1) := lt_of_lt_of_le hz (hmono.1 _)
      simp [hz,hz']
    · simp [hz]
  have hanti1 : AntitoneIn 1 σ := by
    intro c
    change decide (c.2.2 < H (c.1,c.2.1+1)) ≤
      decide (c.2.2 < H (c.1,c.2.1))
    by_cases hz : c.2.2 < H (c.1,c.2.1+1)
    · have hz' : c.2.2 < H (c.1,c.2.1) := lt_of_lt_of_le hz (hmono.2 _)
      simp [hz,hz']
    · simp [hz]
  have hanti2 : AntitoneIn 2 σ := by
    intro c
    change decide (c.2.2+1 < H (c.1,c.2.1)) ≤
      decide (c.2.2 < H (c.1,c.2.1))
    by_cases hz : c.2.2+1 < H (c.1,c.2.1)
    · have hz' : c.2.2 < H (c.1,c.2.1) := by omega
      simp [hz,hz']
    · simp [hz]
  have hf0 : tetris 0 σ = σ := tetris_eq_self_of_antitone 0 σ (hends 0) hanti0
  have hf1 : tetris 1 σ = σ := tetris_eq_self_of_antitone 1 σ (hends 1) hanti1
  have hf2 : tetris 2 σ = σ := tetris_eq_self_of_antitone 2 σ (hends 2) hanti2
  have hcol : TiltedIsing.columnHeight σ = H := by
    funext x
    rw [← charge_column_eq_columnHeight]
    exact charge_graphColumn (H x)
  have hT2 : physicalSosT2Height H = H := by
    unfold physicalSosT2Height
    rw [hf2,hf1,hcol]
  have hT1 : physicalSosT1Height H = H := by
    unfold physicalSosT1Height
    rw [hf0,hcol]
  unfold physicalSosFinalHeight
  rw [hT2,hT1]

private def physicalSosMonotoneVerticalWindowEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalSosMonotoneWindow n Θ₁ Θ₂ (((n : ℕ) : ℤ)^2) ≃
      PhysicalSosMonotoneRoot n Θ₁ Θ₂ := by
  let e := physicalSosVerticalWindowEquiv n Θ₁ Θ₂
  have hprop (S : ChargeWindow
      (fun H : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalHmsosVolume n H.1)
      (((n : ℕ) : ℤ)^2)) :
      physicalSosMonotone S.1.1 ↔ physicalSosMonotone (e S).1 := by
    constructor
    · intro h
      have hroot : (e S).1 = physicalHmsosTranslate (0,0,-S.1.1 (0,0)) S.1.1 := by
        rfl
      rw [hroot]
      exact physicalSosMonotone_translate (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂)
        h (0,0,-S.1.1 (0,0))
    · intro h
      have hroot : (e S).1 = physicalHmsosTranslate (0,0,-S.1.1 (0,0)) S.1.1 := rfl
      rw [hroot] at h
      have hback := physicalSosMonotone_translate (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂)
        h (0,0,S.1.1 (0,0))
      have hshift : physicalHmsosTranslate (0,0,S.1.1 (0,0))
          (physicalHmsosTranslate (0,0,-S.1.1 (0,0)) S.1.1) = S.1.1 := by
        funext x
        rcases x with ⟨x,y⟩
        simp [physicalHmsosTranslate]
      rw [hshift] at hback
      exact hback
  exact e.subtypeEquiv hprop

private def physicalSosMonotoneVerticalWideWindowEquiv
    (n Θ₁ Θ₂ : ℕ+) (m : ℕ) :
    PhysicalSosMonotoneWindow n Θ₁ Θ₂ (((n : ℕ) : ℤ)^2 * (m : ℤ)) ≃
      PhysicalSosMonotoneWindow n Θ₁ Θ₂ (((n : ℕ) : ℤ)^2) × Fin m := by
  let V : PhysicalSosHeightClass n Θ₁ Θ₂ → ℤ := fun H => physicalHmsosVolume n H.1
  let a : ℤ → PhysicalSosHeightClass n Θ₁ Θ₂ → PhysicalSosHeightClass n Θ₁ Θ₂ :=
    fun k H => physicalSosHeightAction (0,0,k) H
  let d : ℤ := ((n : ℕ) : ℤ)^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hV (k H) : V (a k H) = V H + d*k := by
    have h := physicalSosVolume_translate n Θ₁ Θ₂ H.1 H.2 (0,0,k)
    dsimp [V,a,d,physicalSosHeightAction] at h ⊢
    simp only [mul_zero,zero_add] at h
    linarith
  have ha (k l H) : a k (a l H) = a (k+l) H := by
    dsimp [a]
    exact physicalSosHeightAction_comp _ _ _
  have h0 (H) : a 0 H = H := by dsimp [a]; exact physicalSosHeightAction_zero H
  let e := chargeWindowEquiv V a d hd m hV ha h0
  have hprop (S : ChargeWindow V (d*((m:ℕ):ℤ))) :
      physicalSosMonotone S.1.1 ↔ physicalSosMonotone (e S).1.1 := by
    constructor
    · intro h
      change physicalSosMonotone (physicalHmsosTranslate _ S.1.1)
      exact physicalSosMonotone_translate (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂)
        h (0,0,-(V S.1 / d))
    · intro h
      change physicalSosMonotone (physicalHmsosTranslate (0,0,-(V S.1 / d)) S.1.1) at h
      have hback := physicalSosMonotone_translate (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂)
        h (0,0,(V S.1 / d))
      change physicalSosMonotone (physicalHmsosTranslate (0,0,(V S.1 / d))
        (physicalHmsosTranslate (0,0,-(V S.1 / d)) S.1.1)) at hback
      have hshift : physicalHmsosTranslate (0,0,(V S.1 / d))
          (physicalHmsosTranslate (0,0,-(V S.1 / d)) S.1.1) = S.1.1 := by
        funext x
        rcases x with ⟨x,y⟩
        simp [physicalHmsosTranslate]
      rw [hshift] at hback
      exact hback
  exact (e.subtypeEquiv hprop).trans
    (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun x : ChargeWindow V d => physicalSosMonotone x.1))

private def physicalSosMonotoneDiagonalWideWindowEquiv
    (n Θ₁ Θ₂ : ℕ+) (m : ℕ) :
    PhysicalSosMonotoneWindow n Θ₁ Θ₂
        ((((n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ) : ℤ) * (m : ℤ)) ≃
      PhysicalSosMonotoneWindow n Θ₁ Θ₂
        (((n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ) : ℤ) × Fin m := by
  let V : PhysicalSosHeightClass n Θ₁ Θ₂ → ℤ := fun H => physicalHmsosVolume n H.1
  let a : ℤ → PhysicalSosHeightClass n Θ₁ Θ₂ → PhysicalSosHeightClass n Θ₁ Θ₂ :=
    fun k H => physicalSosHeightAction (k,k,k) H
  let d : ℤ := (((n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ) : ℤ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hV (k H) : V (a k H) = V H + d*k := by
    have h := physicalSosVolume_translate n Θ₁ Θ₂ H.1 H.2 (k,k,k)
    dsimp [V,a,d,physicalSosHeightAction] at h ⊢
    push_cast at h ⊢
    nlinarith
  have ha (k l H) : a k (a l H) = a (k+l) H := by
    dsimp [a]
    exact physicalSosHeightAction_comp _ _ _
  have h0 (H) : a 0 H = H := by dsimp [a]; exact physicalSosHeightAction_zero H
  let e := chargeWindowEquiv V a d hd m hV ha h0
  have hprop (S : ChargeWindow V (d*((m:ℕ):ℤ))) :
      physicalSosMonotone S.1.1 ↔ physicalSosMonotone (e S).1.1 := by
    constructor
    · intro h
      change physicalSosMonotone (physicalHmsosTranslate _ S.1.1)
      exact physicalSosMonotone_translate (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂)
        h (-(V S.1 / d),-(V S.1 / d),-(V S.1 / d))
    · intro h
      change physicalSosMonotone
        (physicalHmsosTranslate (-(V S.1 / d),-(V S.1 / d),-(V S.1 / d)) S.1.1) at h
      have hback := physicalSosMonotone_translate (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂) h
        (V S.1 / d,V S.1 / d,V S.1 / d)
      change physicalSosMonotone
        (physicalHmsosTranslate (V S.1 / d,V S.1 / d,V S.1 / d)
          (physicalHmsosTranslate (-(V S.1 / d),-(V S.1 / d),-(V S.1 / d)) S.1.1)) at hback
      have hshift : physicalHmsosTranslate (V S.1 / d,V S.1 / d,V S.1 / d)
          (physicalHmsosTranslate (-(V S.1 / d),-(V S.1 / d),-(V S.1 / d)) S.1.1) =
            S.1.1 := by
        funext x
        rcases x with ⟨x,y⟩
        simp [physicalHmsosTranslate]
      rw [hshift] at hback
      exact hback
  exact (e.subtypeEquiv hprop).trans
    (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun x : ChargeWindow V d => physicalSosMonotone x.1))

private theorem physicalSosHeight_monotone_of_graph_monotone
    (H : ℤ × ℤ → ℤ) (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ)
    (hmono : Monotone3 σ) (hheight : TiltedIsing.columnHeight σ = H) :
    physicalSosMonotone H := by
  constructor
  · intro x
    by_contra hn
    have hlt : H x < H (x.1+1,x.2) := by omega
    let z := H x
    have htrue : σ (x.1+1,x.2,z) = true := by
      calc
        σ (x.1+1,x.2,z) = decide (z < TiltedIsing.columnHeight σ (x.1+1,x.2)) :=
          hgraph (x.1+1,x.2) z
        _ = true := decide_eq_true (by rw [hheight]; dsimp [z]; omega)
    have hstep := hmono (x.1+1,x.2,z) 0 htrue
    have hcoord : (x.1+1,x.2,z) - TiltedIsing.unitVec 0 = (x.1,x.2,z) := by
      ext <;> simp [TiltedIsing.unitVec]
    rw [hcoord] at hstep
    have hfalse : σ (x.1,x.2,z) = false := by
      calc
        σ (x.1,x.2,z) = decide (z < TiltedIsing.columnHeight σ x) := hgraph x z
        _ = false := decide_eq_false (by rw [hheight]; simp [z])
    rw [hfalse] at hstep
    cases hstep
  · intro x
    by_contra hn
    have hlt : H x < H (x.1,x.2+1) := by omega
    let z := H x
    have htrue : σ (x.1,x.2+1,z) = true := by
      calc
        σ (x.1,x.2+1,z) = decide (z < TiltedIsing.columnHeight σ (x.1,x.2+1)) :=
          hgraph (x.1,x.2+1) z
        _ = true := decide_eq_true (by rw [hheight]; dsimp [z]; omega)
    have hstep := hmono (x.1,x.2+1,z) 1 htrue
    have hcoord : (x.1,x.2+1,z) - TiltedIsing.unitVec 1 = (x.1,x.2,z) := by
      ext <;> simp [TiltedIsing.unitVec]
    rw [hcoord] at hstep
    have hfalse : σ (x.1,x.2,z) = false := by
      calc
        σ (x.1,x.2,z) = decide (z < TiltedIsing.columnHeight σ x) := hgraph x z
        _ = false := decide_eq_false (by rw [hheight]; simp [z])
    rw [hfalse] at hstep
    cases hstep

private theorem physicalSosGraph_of_vertical_antitone
    (σ : Cube → Bool) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 2 σ) : IsGraphConfiguration σ := by
  intro x z
  let ω := fiber 2 σ (x.1,x.2,0)
  have hω : HasEnds ω := hends (x.1,x.2,0)
  have hantiω : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hk := hmono (x.1,x.2,k)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
  have heq := sorted_unique ω hω ω hω hantiω rfl
  have heval := congrFun heq z
  have hcol : charge ω = TiltedIsing.columnHeight σ x := by
    simpa [ω] using charge_column_eq_columnHeight σ x
  simpa [ω, fiber, setCubeCoord, sorted, hcol] using heval

private theorem diagonalTilingVolumeLift_monotone (n Θ₁ Θ₂ : ℕ+)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    physicalSosMonotone (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) := by
  let H := diagonalTilingHeight n Θ₁ Θ₂ M.1
  have hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa [H] using diagonalTilingHeight_mem n Θ₁ Θ₂ M.1 M.2
  have hcfg := diagonalTilingHeight_rootingT1 n Θ₁ Θ₂ M.1 M.2
  have hmono := (rootingT1_surface_conditions n Θ₁ Θ₂ H hH).1
  have hanti2 := TiltedIsing.Impl.Hmsos.hmsos_antitone_of_monotone3 hmono 2
  have hgraph : IsGraphConfiguration (rootingT1Config H) :=
    physicalSosGraph_of_vertical_antitone (rootingT1Config H)
      ((rootingT1_surface_conditions n Θ₁ Θ₂ H hH).2.1 2) hanti2
  have hheight : TiltedIsing.columnHeight (rootingT1Config H) = H := by
    rw [hcfg]
    rfl
  have hbase := physicalSosHeight_monotone_of_graph_monotone H
    (rootingT1Config H) hgraph hmono hheight
  have hshift := physicalSosMonotone_translate (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂)
    hbase (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
      diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
      diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2)
  simpa [diagonalTilingVolumeLift, H] using hshift

/-- The canonical diagonal lift of a matching is monotone. -/
theorem physicalInterface_diagonalTilingVolumeLift_monotone (n Θ₁ Θ₂ : ℕ+)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    physicalSosMonotone (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) :=
  diagonalTilingVolumeLift_monotone n Θ₁ Θ₂ M

/-- Monotone SOS heights are fixed by the complete sorting history. -/
theorem physicalInterface_monotoneSortingFixed {n Θ₁ Θ₂ : ℕ+}
    (H : ℤ × ℤ → ℤ) (hH : H ∈ fGamma n Θ₁ Θ₂)
    (hmono : physicalSosMonotone H) :
    physicalSosFinalHeight H = H :=
  physicalSosMonotone_sortingFixed H hH hmono

private def physicalSosMonotoneDiagonalWindowOfMatching
    (n Θ₁ Θ₂ : ℕ+) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    PhysicalSosMonotoneWindow n Θ₁ Θ₂
      (((n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ) : ℤ) := by
  have hphys : diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2 ∈
      physicalHmsosHeights n Θ₁ Θ₂ :=
    (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M.1 M.2).1
  have hroot : diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2 ∈
      physicalHmsosRootingClass n Θ₁ Θ₂ := by
    rw [physicalHmsosRootingClass_eq_periods]
    exact hphys
  refine ⟨⟨⟨diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2,
    hroot.1⟩,
    (diagonalTilingVolumeLift_volume_window n Θ₁ Θ₂ M.1 M.2)⟩,
    diagonalTilingVolumeLift_monotone n Θ₁ Θ₂ M⟩

private def physicalSosMonotoneDiagonalWindowEquiv
    (n Θ₁ Θ₂ : ℕ+) :
    PhysicalSosMonotoneWindow n Θ₁ Θ₂
        (((n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ) : ℤ) ≃
      RootingVolumeTorusTiling n Θ₁ Θ₂ := by
  let e := physicalSosMatchingFiberEquiv n Θ₁ Θ₂
  refine {
    toFun := fun S => (e S.1).1
    invFun := physicalSosMonotoneDiagonalWindowOfMatching n Θ₁ Θ₂
    left_inv := ?_
    right_inv := ?_ }
  · intro S
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have hfixed := physicalSosMonotone_sortingFixed
      S.1.1.1 S.1.1.2 S.2
    have hfiber := (e S.1).2.2
    exact (hfixed.symm.trans hfiber).symm
  · intro M
    apply Subtype.ext
    let A := physicalSosMonotoneDiagonalWindowOfMatching n Θ₁ Θ₂ M
    have hsort := physicalSosMonotone_sortingFixed
      A.1.1.1 A.1.1.2 A.2
    let hfiber : PhysicalSosMatchingFiber n Θ₁ Θ₂ M :=
      ⟨A.1.1, hsort⟩
    have hwindow : e.symm ⟨M,hfiber⟩ = A.1 := by
      apply Subtype.ext
      apply Subtype.ext
      dsimp [Equiv.symm, e, physicalSosMatchingFiberEquiv, hfiber,
        A, physicalSosMonotoneDiagonalWindowOfMatching]
    have hr := congrArg (fun p => p.1) (e.right_inv ⟨M,hfiber⟩)
    change (e (e.symm ⟨M,hfiber⟩)).1 = M at hr
    rw [hwindow] at hr
    exact congrArg Subtype.val hr

private def physicalSosMonotoneRootVerticalWindowEquiv
    (n Θ₁ Θ₂ : ℕ+) :
    PhysicalSosMonotoneRoot n Θ₁ Θ₂ ≃
      PhysicalSosMonotoneWindow n Θ₁ Θ₂ (((n : ℕ) : ℤ)^2) :=
  (physicalSosMonotoneVerticalWindowEquiv n Θ₁ Θ₂).symm

/-- The number of physically rooted zero-excess interfaces is the common-strip
ratio of the horizontal torus matchings. This is `G_Γ=(n²/N₀)|𝓜_Γ|` from
the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
private theorem physicalInterfaceGroundStateCount_card (n Θ₁ Θ₂ : ℕ+) :
    (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) =
      (((n : ℕ)^2 : ℝ) /
        ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) *
        (Nat.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) := by
  classical
  let N : ℕ := (n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ))
  let n2 : ℕ := (n : ℕ)^2
  let VFund := PhysicalSosMonotoneWindow n Θ₁ Θ₂ (((n : ℕ) : ℤ)^2)
  let VWide := PhysicalSosMonotoneWindow n Θ₁ Θ₂ (((n : ℕ) : ℤ)^2 * (N : ℤ))
  let DFund := PhysicalSosMonotoneWindow n Θ₁ Θ₂ (N : ℤ)
  let DWide := PhysicalSosMonotoneWindow n Θ₁ Θ₂ ((N : ℤ) * (n2 : ℤ))
  let eV := physicalSosMonotoneVerticalWideWindowEquiv n Θ₁ Θ₂ N
  let eD := physicalSosMonotoneDiagonalWideWindowEquiv n Θ₁ Θ₂ n2
  have hwidth : (((n : ℕ) : ℤ)^2 * (N : ℤ)) = (N : ℤ) * (n2 : ℤ) := by
    dsimp [N,n2]
    push_cast
    ring
  let eCast : VWide ≃ DWide :=
    Equiv.cast (congrArg (PhysicalSosMonotoneWindow n Θ₁ Θ₂) hwidth)
  let eRoot := physicalSosMonotoneRootVerticalWindowEquiv n Θ₁ Θ₂
  let eDiag := physicalSosMonotoneDiagonalWindowEquiv n Θ₁ Θ₂
  let eGround := physicalInterfaceGroundStateToMonotoneEquiv
    (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂)
  letI : Finite (RootingVolumeTorusTiling n Θ₁ Θ₂) :=
    (gammaCompatible_finite n Θ₁ Θ₂).to_subtype
  letI : Fintype (RootingVolumeTorusTiling n Θ₁ Θ₂) := Fintype.ofFinite _
  letI : Fintype DFund := Fintype.ofEquiv _ eDiag.symm
  letI : Fintype DWide := Fintype.ofEquiv _ eD.symm
  letI : Fintype VWide := Fintype.ofEquiv _ eCast.symm
  have injV : Function.Injective (fun x : VFund => eV.symm (x,0)) := by
    intro x y h
    have hh := congrArg eV h
    simpa using congrArg Prod.fst hh
  letI : Finite VFund := Finite.of_injective (fun x : VFund => eV.symm (x,0)) injV
  letI : Fintype VFund := Fintype.ofFinite _
  letI : Fintype (PhysicalSosMonotoneRoot n Θ₁ Θ₂) := Fintype.ofEquiv _ eRoot.symm
  letI : Fintype (PhysicalInterfaceGroundStates n Θ₁ Θ₂) :=
    Fintype.ofEquiv _ eGround.symm
  have hVcard : Fintype.card VWide = Fintype.card VFund * N := by
    have h := Fintype.card_congr eV
    simpa [eV, VFund, VWide, Fintype.card_prod] using h
  have hDcard : Fintype.card DWide = Fintype.card DFund * n2 := by
    have h := Fintype.card_congr eD
    simpa [eD, DFund, DWide, N, n2, Fintype.card_prod] using h
  have hstrip : Fintype.card VFund * N = Fintype.card DFund * n2 := by
    calc
      Fintype.card VFund * N = Fintype.card VWide := hVcard.symm
      _ = Fintype.card DWide := Fintype.card_congr eCast
      _ = Fintype.card DFund * n2 := hDcard
  have hroot : Fintype.card (PhysicalSosMonotoneRoot n Θ₁ Θ₂) =
      Fintype.card VFund := Fintype.card_congr eRoot
  have hground : Fintype.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) =
      Fintype.card (PhysicalSosMonotoneRoot n Θ₁ Θ₂) :=
    Fintype.card_congr eGround
  have hmatch : Fintype.card DFund =
      Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) :=
    Fintype.card_congr eDiag
  have hstrip' :
      Fintype.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) * N =
        Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) * n2 := by
    calc
      Fintype.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) * N =
          Fintype.card VFund * N := by rw [hground, hroot]
      _ = Fintype.card DFund * n2 := hstrip
      _ = Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) * n2 := by rw [hmatch]
  have hreal :
      (Fintype.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) * (N : ℝ) =
        (Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) * (n2 : ℝ) := by
    exact_mod_cast hstrip'
  have hN : (0 : ℝ) < (N : ℝ) := by
    dsimp [N]
    positivity
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  field_simp
  dsimp [N,n2] at hreal ⊢
  calc
    _ = (Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) *
        (((n : ℕ)^2 : ℕ) : ℝ) := hreal
    _ = _ := by push_cast; ring

/-- Zero-excess rooted interfaces are exactly the monotone graph interfaces,
and their count is the common-strip ratio of the horizontal matchings.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceGroundStateCount {n Θ₁ Θ₂ : ℕ+} :
    (∀ I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      physicalInterfaceExcessEnergy I.1 = 0 ↔
        (physicalSosMonotone (physicalInterfaceRootThirdStageSos I).1 ∧
          I.1.1 = sosSpin (physicalInterfaceRootThirdStageSos I).1)) ∧
    (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) =
      (((n : ℕ)^2 : ℝ) /
        ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) *
        (Nat.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) := by
  constructor
  · intro I
    exact physicalInterfaceGroundState_zeroStratumCharacterization I
  · exact physicalInterfaceGroundStateCount_card n Θ₁ Θ₂

/-!
## `prop:physical-interface-law#ground-state-count`
(the proof of Proposition 6.19 [`prop:physical-interface-law`]).

Verbatim Lean statement:

```lean
theorem physicalInterfaceGroundStateCount {n Θ₁ Θ₂ : ℕ+} :
    (∀ I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      physicalInterfaceExcessEnergy I.1 = 0 ↔
        (physicalSosMonotone (physicalInterfaceRootThirdStageSos I).1 ∧
          I.1.1 = sosSpin (physicalInterfaceRootThirdStageSos I).1)) ∧
    (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) =
      (((n : ℕ)^2 : ℝ) /
        ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) *
        (Nat.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ)
```

* Fixed torus and slopes: the implicit `n Θ₁ Θ₂` binders.
* Physically rooted interfaces: quantified by `I : PhysicalInterfaceRoot ...`.
* Zero-excess identification: the first conjunct equates `E(I)=0` with monotonicity
  of the third-stage height and equality of the interface with its graph.
* Ground-state count `G_Γ`: the second conjunct counts the exact zero-excess subtype
  `PhysicalInterfaceGroundStates`.
* Matching carrier `𝓜_Γ`: `RootingVolumeTorusTiling` is the gamma-compatible tiling subtype.
* Common-strip factor `n²/N₀`: the real factor uses `N₀=n(n+Θ₁+Θ₂)`.
-/

end
end TiltedIsing.Impl.Transfer
