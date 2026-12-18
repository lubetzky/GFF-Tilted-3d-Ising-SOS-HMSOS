-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.SortingPeriodic
public import TiltedIsing.Impl.Tetris.DotArrow
public import TiltedIsing.Frozen.Defs.IsingLaw

import TiltedIsing.Impl.Models.Basic
import TiltedIsing.Impl.PhaseTree.Periods

/-!
# Torus image-law and fiber-truncation interface

This file uses the frozen tilted-torus configuration space and its Ising energy. The fiber
truncation predicate is the auxiliary restriction from eq. (2.10) [`eq:fiber-truncation`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The frozen Ising carrier at the cutoff used by `TiltedIsing.isingLaw`
(Definition 1.1 [`def:3dIsing`]; Definition 2.3 [`def:image-law`]). -/
abbrev IsingTorusConfig (n Θ₁ Θ₂ : ℕ+) :=
  {σ : Cube → Bool // σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂
    ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊}

/-- The Ising-interface Tetris image on the frozen torus carrier, in the source order
`T₁ ∘ T₂ ∘ T₃` (Definition 2.3 [`def:image-law`]). -/
noncomputable def tetrisImage (n Θ₁ Θ₂ : ℕ+) (I : IsingTorusConfig n Θ₁ Θ₂) :
    IsingTorusConfig n Θ₁ Θ₂ := by
  refine ⟨tetris 0 (tetris 1 (tetris 2 I.1)), ?_⟩
  exact (successive_images_periodic n Θ₁ Θ₂ _ I.1 I.2).2.2.1.1

/-- The reference monotone area in the fixed tilted sector, counting the three plaquette
orientations (Definition 2.3 [`def:image-law`]). -/
def sectorArea (n Θ₁ Θ₂ : ℕ+) : ℕ :=
  (n : ℕ) ^ 2 + (n : ℕ) * (Θ₁ : ℕ) + (n : ℕ) * (Θ₂ : ℕ)

/-- Excess energy above the reference monotone area in the fixed sector
(Definition 2.3 [`def:image-law`]). -/
noncomputable def excessEnergy (n Θ₁ Θ₂ : ℕ+) (I : IsingTorusConfig n Θ₁ Θ₂) : ℝ :=
  (TiltedIsing.isingEnergy n I.1 : ℝ) - (sectorArea n Θ₁ Θ₂ : ℝ)

/-- The unnormalized image weight, summed over the full fiber of the torus sorting map
(Definition 2.3 [`def:image-law`]). -/
noncomputable def imageFiberWeight (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (φ : IsingTorusConfig n Θ₁ Θ₂) : ℝ :=
  ∑' I : {I : IsingTorusConfig n Θ₁ Θ₂ // tetrisImage n Θ₁ Θ₂ I = φ},
    Real.exp (-β * excessEnergy n Θ₁ Θ₂ I.1)

/-- The normalized image-law mass on torus configurations
(Definition 2.3 [`def:image-law`]). -/
noncomputable def imageLawMass (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (φ : IsingTorusConfig n Θ₁ Θ₂) : ℝ :=
  imageFiberWeight β n Θ₁ Θ₂ φ /
    ∑' ψ : IsingTorusConfig n Θ₁ Θ₂, imageFiberWeight β n Θ₁ Θ₂ ψ

/-- The frozen torus image law uses the Tetris composition, excess energy, fiber Boltzmann sum,
and normalized image mass displayed in the source (Definition 2.3 [`def:image-law`]). -/
theorem imageLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (I φ : IsingTorusConfig n Θ₁ Θ₂) :
    excessEnergy n Θ₁ Θ₂ I =
        (TiltedIsing.isingEnergy n I.1 : ℝ) - (sectorArea n Θ₁ Θ₂ : ℝ) ∧
      imageFiberWeight β n Θ₁ Θ₂ φ =
        (∑' J : {J : IsingTorusConfig n Θ₁ Θ₂ // tetrisImage n Θ₁ Θ₂ J = φ},
          Real.exp (-β * excessEnergy n Θ₁ Θ₂ J.1)) ∧
      imageLawMass β n Θ₁ Θ₂ φ = imageFiberWeight β n Θ₁ Θ₂ φ /
        ∑' ψ : IsingTorusConfig n Θ₁ Θ₂, imageFiberWeight β n Θ₁ Θ₂ ψ := by
  constructor
  · rfl
  constructor <;> rfl

/-- A fiber is truncated at distance `J` from the reference height when it agrees with the
reference step at every integer level farther than `J` away
(eq. (2.10) [`eq:fiber-truncation`]). -/
def FiberTruncation (h : Square → ℤ) (J : ℕ) (ω : Square → ℤ → Bool) : Prop :=
  ∀ v k, J < (k - h v).natAbs → ω v k = decide (k < h v)

private noncomputable def isingTorusConfig_fintype (n Θ₁ Θ₂ : ℕ+) :
    Fintype (IsingTorusConfig n Θ₁ Θ₂) :=
  (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂
    ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊).fintype

attribute [instance_reducible] isingTorusConfig_fintype

private theorem isingTorusConfig_nonempty (n Θ₁ Θ₂ : ℕ+) :
    Nonempty (IsingTorusConfig n Θ₁ Θ₂) := by
  obtain ⟨σ, hσ⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂
    ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊
  exact ⟨⟨σ, hσ.1⟩⟩

private theorem tetris_eq_self_of_antitone (i : Fin 3) (σ : Cube → Bool)
    (hends : HasFiberEnds i σ) (hmono : AntitoneIn i σ) : tetris i σ = σ := by
  funext c
  let ω := fiber i σ c
  have hw : HasEnds ω := hends c
  have hstep (z : ℤ) : stepCube (setCubeCoord c i z) i =
      setCubeCoord c i (z + 1) := by
    fin_cases i <;> rfl
  have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro z
    have h := hmono (setCubeCoord c i z)
    change σ (stepCube (setCubeCoord c i z) i) ≤ σ (setCubeCoord c i z) at h
    rw [hstep z] at h
    simpa [ω, fiber] using h)
  have hsorted := sorted_unique ω hw ω hw hanti rfl
  have hval := congrFun hsorted.symm (cubeCoord c i)
  have hc : setCubeCoord c i (cubeCoord c i) = c := by
    fin_cases i <;> rfl
  change sorted (fiber i σ c) (cubeCoord c i) = σ c
  simpa [ω, fiber, hc] using hval

private theorem imageLaw_tetris_fixed_of_monotone (n Θ₁ Θ₂ : ℕ+)
    (I : IsingTorusConfig n Θ₁ Θ₂) (hmono : IsMonotoneSurface I.1) :
    tetrisImage n Θ₁ Θ₂ I = I := by
  rcases hmono with ⟨h0, h1, h2⟩
  have hends := TiltedIsing.Impl.Tetris.hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ I.1 I.2
  have hfix2 := tetris_eq_self_of_antitone 2 I.1 (hends 2) h2
  have hfix1 := tetris_eq_self_of_antitone 1 I.1 (hends 1) h1
  have hfix0 := tetris_eq_self_of_antitone 0 I.1 (hends 0) h0
  apply Subtype.ext
  simp [tetrisImage, hfix2, hfix1, hfix0]

private theorem columnHeight_shift₁ (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (x y : ℤ) :
    TiltedIsing.columnHeight σ (x + (n : ℕ), y) =
      TiltedIsing.columnHeight σ (x, y) - (Θ₁ : ℕ) := by
  let h₀ := TiltedIsing.columnHeight σ (x, y)
  let h₁ := TiltedIsing.columnHeight σ (x + (n : ℕ), y)
  have hcut (z : ℤ) : z - (Θ₁ : ℕ) < h₁ ↔ z < h₀ := by
    have hp := (hσ.1 (x, y, z)).1
    have hb : decide (z - (Θ₁ : ℕ) < h₁) = decide (z < h₀) := by
      calc
        decide (z - (Θ₁ : ℕ) < h₁) = σ (x + (n : ℕ), y, z - (Θ₁ : ℕ)) :=
          (hgraph (x + (n : ℕ), y) (z - (Θ₁ : ℕ))).symm
        _ = σ (x, y, z) := hp
        _ = decide (z < h₀) := hgraph (x, y) z
    constructor
    · intro hz
      have htrue : decide (z - (Θ₁ : ℕ) < h₁) = true := decide_eq_true hz
      rw [hb] at htrue
      exact of_decide_eq_true htrue
    · intro hz
      have htrue : decide (z < h₀) = true := decide_eq_true hz
      rw [← hb] at htrue
      exact of_decide_eq_true htrue
  have hleft : h₁ + (Θ₁ : ℕ) ≤ h₀ := by
    have hnot : ¬ h₀ - (Θ₁ : ℕ) < h₁ := by
      intro hh
      have h := (hcut h₀).mp hh
      omega
    omega
  have hright : h₀ ≤ h₁ + (Θ₁ : ℕ) := by
    have h := (hcut (h₀ - 1)).mpr (by omega)
    omega
  change h₁ = h₀ - (Θ₁ : ℕ)
  omega

private theorem columnHeight_shift₂ (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (x y : ℤ) :
    TiltedIsing.columnHeight σ (x, y + (n : ℕ)) =
      TiltedIsing.columnHeight σ (x, y) - (Θ₂ : ℕ) := by
  let h₀ := TiltedIsing.columnHeight σ (x, y)
  let h₁ := TiltedIsing.columnHeight σ (x, y + (n : ℕ))
  have hcut (z : ℤ) : z - (Θ₂ : ℕ) < h₁ ↔ z < h₀ := by
    have hp := (hσ.1 (x, y, z)).2
    have hb : decide (z - (Θ₂ : ℕ) < h₁) = decide (z < h₀) := by
      calc
        decide (z - (Θ₂ : ℕ) < h₁) = σ (x, y + (n : ℕ), z - (Θ₂ : ℕ)) :=
          (hgraph (x, y + (n : ℕ)) (z - (Θ₂ : ℕ))).symm
        _ = σ (x, y, z) := hp
        _ = decide (z < h₀) := hgraph (x, y) z
    constructor
    · intro hz
      have htrue : decide (z - (Θ₂ : ℕ) < h₁) = true := decide_eq_true hz
      rw [hb] at htrue
      exact of_decide_eq_true htrue
    · intro hz
      have htrue : decide (z < h₀) = true := decide_eq_true hz
      rw [← hb] at htrue
      exact of_decide_eq_true htrue
  have hleft : h₁ + (Θ₂ : ℕ) ≤ h₀ := by
    have hnot : ¬ h₀ - (Θ₂ : ℕ) < h₁ := by
      intro hh
      have h := (hcut h₀).mp hh
      omega
    omega
  have hright : h₀ ≤ h₁ + (Θ₂ : ℕ) := by
    have h := (hcut (h₀ - 1)).mpr (by omega)
    omega
  change h₁ = h₀ - (Θ₂ : ℕ)
  omega

private abbrev AreaCell (n : ℕ+) := Fin (n : ℕ) × Fin (n : ℕ)

private abbrev AreaBondIndex (n : ℕ+) := Fin 3 × AreaCell n

private def areaCube {n : ℕ+} (u : AreaCell n) (z : ℤ) : Cube :=
  (((u.1.val : ℕ) : ℤ), ((u.2.val : ℕ) : ℤ), z)

private def areaCellBondPositions (σ : Cube → Bool) (i : Fin 3)
    {n : ℕ+} (u : AreaCell n) : Set ℤ :=
  {z | σ (areaCube u z) ≠ σ (stepCube (areaCube u z) i)}

private def areaCellBonds (σ : Cube → Bool) (i : Fin 3)
    {n : ℕ+} (u : AreaCell n) : Set (Bond) :=
  (fun z => (areaCube u z, i)) '' areaCellBondPositions σ i u

private def areaBonds (n : ℕ+) (σ : Cube → Bool) : Set Bond :=
  {p | 0 ≤ p.1.1 ∧ p.1.1 < ((n : ℕ) : ℤ) ∧
    0 ≤ p.1.2.1 ∧ p.1.2.1 < ((n : ℕ) : ℤ) ∧ p ∈ disagreementBonds σ}

private def areaBondsByIndex (σ : Cube → Bool) {n : ℕ+} (q : AreaBondIndex n) : Set Bond :=
  areaCellBonds σ q.1 q.2

private theorem stepCube_eq_add_unitVec (c : Cube) (i : Fin 3) :
    stepCube c i = c + TiltedIsing.unitVec i := by
  fin_cases i <;>
    simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.add_def]

private theorem areaHeight_monoX (σ : Cube → Bool) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 0 σ) (x y : ℤ) :
    TiltedIsing.columnHeight σ (x + 1, y) ≤ TiltedIsing.columnHeight σ (x, y) := by
  rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
  apply charge_mono (fiber 2 σ (x + 1, y, 0)) (fiber 2 σ (x, y, 0))
  · exact hends (x + 1, y, 0)
  · exact hends (x, y, 0)
  · intro z
    have h := hmono (x, y, z)
    simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using h

private theorem areaHeight_monoY (σ : Cube → Bool) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 1 σ) (x y : ℤ) :
    TiltedIsing.columnHeight σ (x, y + 1) ≤ TiltedIsing.columnHeight σ (x, y) := by
  rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
  apply charge_mono (fiber 2 σ (x, y + 1, 0)) (fiber 2 σ (x, y, 0))
  · exact hends (x, y + 1, 0)
  · exact hends (x, y, 0)
  · intro z
    have h := hmono (x, y, z)
    simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using h

private theorem areaCellBondPositions_zero (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 0 σ) {n : ℕ+} (u : AreaCell n) :
    areaCellBondPositions σ 0 u =
      Set.Ico (TiltedIsing.columnHeight σ ((u.1 : ℕ) + 1, (u.2 : ℕ)))
        (TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ))) := by
  let x : ℤ := (u.1.val : ℤ)
  let y : ℤ := (u.2.val : ℤ)
  let h₀ := TiltedIsing.columnHeight σ (x, y)
  let h₁ := TiltedIsing.columnHeight σ (x + 1, y)
  have hheight : h₁ ≤ h₀ := areaHeight_monoX σ hends hmono x y
  ext z
  simp only [areaCellBondPositions, Set.mem_setOf_eq, Set.mem_Ico,
    areaCube, stepCube, setCubeCoord, cubeCoord]
  change (σ (x, y, z) ≠ σ (x + 1, y, z)) ↔ h₁ ≤ z ∧ z < h₀
  rw [hgraph (x, y) z, hgraph (x + 1, y) z]
  by_cases hz₀ : z < h₀ <;> by_cases hz₁ : z < h₁ <;>
    simp [hz₀, hz₁] <;> omega

private theorem areaCellBondPositions_one (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 1 σ) {n : ℕ+} (u : AreaCell n) :
    areaCellBondPositions σ 1 u =
      Set.Ico (TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ) + 1))
        (TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ))) := by
  let x : ℤ := (u.1.val : ℤ)
  let y : ℤ := (u.2.val : ℤ)
  let h₀ := TiltedIsing.columnHeight σ (x, y)
  let h₁ := TiltedIsing.columnHeight σ (x, y + 1)
  have hheight : h₁ ≤ h₀ := areaHeight_monoY σ hends hmono x y
  ext z
  simp only [areaCellBondPositions, Set.mem_setOf_eq, Set.mem_Ico,
    areaCube, stepCube, setCubeCoord, cubeCoord]
  change (σ (x, y, z) ≠ σ (x, y + 1, z)) ↔ h₁ ≤ z ∧ z < h₀
  rw [hgraph (x, y) z, hgraph (x, y + 1) z]
  by_cases hz₀ : z < h₀ <;> by_cases hz₁ : z < h₁ <;>
    simp [hz₀, hz₁] <;> omega

private theorem areaCellBondPositions_two (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) {n : ℕ+} (u : AreaCell n) :
    areaCellBondPositions σ 2 u =
      {TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ)) - 1} := by
  let x : ℤ := (u.1.val : ℤ)
  let y : ℤ := (u.2.val : ℤ)
  let h := TiltedIsing.columnHeight σ (x, y)
  ext z
  simp only [areaCellBondPositions, Set.mem_setOf_eq, Set.mem_singleton_iff,
    areaCube, stepCube, setCubeCoord, cubeCoord]
  change (σ (x, y, z) ≠ σ (x, y, z + 1)) ↔ z = h - 1
  rw [hgraph (x, y) z, hgraph (x, y) (z + 1)]
  by_cases hz : z < h <;> by_cases hz' : z + 1 < h <;> simp [hz, hz'] <;> omega

private theorem areaCellBonds_finite (σ : Cube → Bool) (hgraph : IsGraphConfiguration σ)
    (hends : HasFiberEnds 2 σ) (h0 : AntitoneIn 0 σ) (h1 : AntitoneIn 1 σ)
    {n : ℕ+} (i : Fin 3) (u : AreaCell n) : (areaCellBonds σ i u).Finite := by
  classical
  fin_cases i
  · have hpos := areaCellBondPositions_zero σ hgraph hends h0 u
    have hfin : (areaCellBondPositions σ 0 u).Finite := hpos ▸ Set.finite_Ico _ _
    simpa [areaCellBonds] using hfin.image (fun z => (areaCube u z, (0 : Fin 3)))
  · have hpos := areaCellBondPositions_one σ hgraph hends h1 u
    have hfin : (areaCellBondPositions σ 1 u).Finite := hpos ▸ Set.finite_Ico _ _
    simpa [areaCellBonds] using hfin.image (fun z => (areaCube u z, (1 : Fin 3)))
  · have hpos := areaCellBondPositions_two σ hgraph u
    have hfin : (areaCellBondPositions σ 2 u).Finite := hpos ▸ Set.finite_singleton _
    simpa [areaCellBonds] using hfin.image (fun z => (areaCube u z, (2 : Fin 3)))

private theorem areaBonds_eq_iUnion (n : ℕ+) (σ : Cube → Bool) :
    areaBonds n σ = ⋃ q : AreaBondIndex n, areaBondsByIndex σ q := by
  classical
  ext p
  constructor
  · intro hp
    rcases p with ⟨⟨x, y, z⟩, i⟩
    rcases hp with ⟨hx0, hxn, hy0, hyn, hp⟩
    let a : Fin (n : ℕ) := ⟨x.toNat, by
      have hn : (n : ℕ) ≠ 0 := Nat.ne_of_gt n.pos
      have := (Int.toNat_lt_of_ne_zero hn).2 hxn
      simpa using this⟩
    let b : Fin (n : ℕ) := ⟨y.toNat, by
      have hn : (n : ℕ) ≠ 0 := Nat.ne_of_gt n.pos
      have := (Int.toNat_lt_of_ne_zero hn).2 hyn
      simpa using this⟩
    have hxa : ((a.val : ℕ) : ℤ) = x := by
      simp [a, Int.toNat_of_nonneg hx0]
    have hyb : ((b.val : ℕ) : ℤ) = y := by
      simp [b, Int.toNat_of_nonneg hy0]
    let q : AreaBondIndex n := ⟨i, ⟨a, b⟩⟩
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    rw [areaBondsByIndex, areaCellBonds]
    rw [Set.mem_image]
    refine ⟨z, ?_, ?_⟩
    · change σ (areaCube (a, b) z) ≠ σ (stepCube (areaCube (a, b) z) i)
      have hcoord : areaCube (a, b) z = (x, y, z) := by
        simp [areaCube, hxa, hyb]
      rw [hcoord, stepCube_eq_add_unitVec]
      exact hp
    · apply Prod.ext
      · apply Prod.ext <;> simp [q, areaCube, hxa, hyb]
      · rfl
  · intro hp
    rcases Set.mem_iUnion.mp hp with ⟨q, hp⟩
    rcases q with ⟨i, u⟩
    simp only [areaBondsByIndex, areaCellBonds, Set.mem_image] at hp
    rcases hp with ⟨z, hz, rfl⟩
    rcases u with ⟨a, b⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change 0 ≤ ((a.val : ℕ) : ℤ)
      positivity
    · change ((a.val : ℕ) : ℤ) < ((n : ℕ) : ℤ)
      exact_mod_cast a.isLt
    · change 0 ≤ ((b.val : ℕ) : ℤ)
      positivity
    · change ((b.val : ℕ) : ℤ) < ((n : ℕ) : ℤ)
      exact_mod_cast b.isLt
    · simpa [disagreementBonds, areaCellBondPositions, stepCube_eq_add_unitVec] using hz

private theorem areaBondsByIndex_pairwiseDisjoint (n : ℕ+) (σ : Cube → Bool) :
    Pairwise (Function.onFun Disjoint (areaBondsByIndex σ : AreaBondIndex n → Set Bond)) := by
  intro a b hab
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  rcases a with ⟨i, ⟨x, y⟩⟩
  rcases b with ⟨j, ⟨x', y'⟩⟩
  simp only [areaBondsByIndex, areaCellBonds, Set.mem_image] at hp hq
  rcases hp with ⟨z, hz, rfl⟩
  rcases hq with ⟨z', hz', heq⟩
  have hi : i = j := (congrArg Prod.snd heq).symm
  have hx : x = x' := by
    have h := congrArg (fun p : Bond => p.1.1) heq
    have hv : x'.val = x.val := by simpa [areaCube] using h
    exact Fin.ext hv.symm
  have hy : y = y' := by
    have h := congrArg (fun p : Bond => p.1.2.1) heq
    have hv : y'.val = y.val := by simpa [areaCube] using h
    exact Fin.ext hv.symm
  exact hab (Prod.ext hi (Prod.ext hx hy))

private theorem areaCellBonds_ncard_zero (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 0 σ) {n : ℕ+} (u : AreaCell n) :
    (areaCellBonds σ 0 u).ncard =
      (TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ)) -
        TiltedIsing.columnHeight σ ((u.1 : ℕ) + 1, (u.2 : ℕ))).toNat := by
  have hinj : Function.Injective (fun z : ℤ => (areaCube u z, (0 : Fin 3))) := by
    intro z z' h
    exact congrArg (fun p : Bond => p.1.2.2) h
  rw [areaCellBonds, Set.ncard_image_of_injective _ hinj,
    areaCellBondPositions_zero σ hgraph hends hmono u, Set.ncard_Ico, Int.card_Ico]

private theorem areaCellBonds_ncard_one (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 1 σ) {n : ℕ+} (u : AreaCell n) :
    (areaCellBonds σ 1 u).ncard =
      (TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ)) -
        TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ) + 1)).toNat := by
  have hinj : Function.Injective (fun z : ℤ => (areaCube u z, (1 : Fin 3))) := by
    intro z z' h
    exact congrArg (fun p : Bond => p.1.2.2) h
  rw [areaCellBonds, Set.ncard_image_of_injective _ hinj,
    areaCellBondPositions_one σ hgraph hends hmono u, Set.ncard_Ico, Int.card_Ico]

private theorem areaCellBonds_ncard_two (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) {n : ℕ+} (u : AreaCell n) :
    (areaCellBonds σ 2 u).ncard = 1 := by
  have hinj : Function.Injective (fun z : ℤ => (areaCube u z, (2 : Fin 3))) := by
    intro z z' h
    exact congrArg (fun p : Bond => p.1.2.2) h
  rw [areaCellBonds, Set.ncard_image_of_injective _ hinj,
    areaCellBondPositions_two σ hgraph u]
  simp

private theorem areaBonds_ncard_eq_finsum (n : ℕ+) (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (h0 : AntitoneIn 0 σ) (h1 : AntitoneIn 1 σ) :
    (areaBonds n σ).ncard = ∑ᶠ q : AreaBondIndex n, (areaBondsByIndex σ q).ncard := by
  classical
  rw [areaBonds_eq_iUnion]
  change (⋃ q : AreaBondIndex n, areaCellBonds σ q.1 q.2).ncard =
    ∑ᶠ q : AreaBondIndex n, (areaCellBonds σ q.1 q.2).ncard
  exact Set.ncard_iUnion_of_finite
    (fun q => areaCellBonds_finite σ hgraph hends h0 h1 q.1 q.2)
    (areaBondsByIndex_pairwiseDisjoint n σ)

private theorem sum_range_adjacent_sub (f : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f k - f (k + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      omega

private theorem areaHeight_sumX (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 0 σ) (y : ℤ) :
    (∑ x ∈ Finset.range (n : ℕ),
      (TiltedIsing.columnHeight σ ((x : ℕ), y) -
        TiltedIsing.columnHeight σ ((x : ℕ) + 1, y)).toNat) = Θ₁ := by
  let H : ℕ → ℤ := fun x => TiltedIsing.columnHeight σ ((x : ℕ), y)
  have hstep (x : ℕ) : H (x + 1) ≤ H x := by
    dsimp [H]
    exact areaHeight_monoX σ hends hmono (x : ℤ) y
  have hperiod : H (n : ℕ) = H 0 - (Θ₁ : ℕ) := by
    dsimp [H]
    simpa using columnHeight_shift₁ n Θ₁ Θ₂ M σ hσ hgraph 0 y
  have hcast :
      (∑ x ∈ Finset.range (n : ℕ),
        ((H x - H (x + 1)).toNat : ℤ)) = (Θ₁ : ℤ) := by
    calc
      (∑ x ∈ Finset.range (n : ℕ),
          ((H x - H (x + 1)).toNat : ℤ)) =
        ∑ x ∈ Finset.range (n : ℕ), (H x - H (x + 1)) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact (Int.eq_natCast_toNat.mpr (sub_nonneg.mpr (hstep x))).symm
      _ = H 0 - H (n : ℕ) := sum_range_adjacent_sub H n
      _ = (Θ₁ : ℤ) := by rw [hperiod]; omega
  change (∑ x ∈ Finset.range (n : ℕ), (H x - H (x + 1)).toNat) = Θ₁
  exact_mod_cast hcast

private theorem areaHeight_sumY (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 1 σ) (x : ℤ) :
    (∑ y ∈ Finset.range (n : ℕ),
      (TiltedIsing.columnHeight σ (x, (y : ℕ)) -
        TiltedIsing.columnHeight σ (x, (y : ℕ) + 1)).toNat) = Θ₂ := by
  let H : ℕ → ℤ := fun y => TiltedIsing.columnHeight σ (x, (y : ℕ))
  have hstep (y : ℕ) : H (y + 1) ≤ H y := by
    dsimp [H]
    exact areaHeight_monoY σ hends hmono x (y : ℤ)
  have hperiod : H (n : ℕ) = H 0 - (Θ₂ : ℕ) := by
    dsimp [H]
    simpa using columnHeight_shift₂ n Θ₁ Θ₂ M σ hσ hgraph x 0
  have hcast :
      (∑ y ∈ Finset.range (n : ℕ),
        ((H y - H (y + 1)).toNat : ℤ)) = (Θ₂ : ℤ) := by
    calc
      (∑ y ∈ Finset.range (n : ℕ),
          ((H y - H (y + 1)).toNat : ℤ)) =
        ∑ y ∈ Finset.range (n : ℕ), (H y - H (y + 1)) := by
          apply Finset.sum_congr rfl
          intro y hy
          exact (Int.eq_natCast_toNat.mpr (sub_nonneg.mpr (hstep y))).symm
      _ = H 0 - H (n : ℕ) := sum_range_adjacent_sub H n
      _ = (Θ₂ : ℤ) := by rw [hperiod]; omega
  change (∑ y ∈ Finset.range (n : ℕ), (H y - H (y + 1)).toNat) = Θ₂
  exact_mod_cast hcast

private theorem areaHeight_sumXFin (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 0 σ) (y : ℤ) :
    (∑ x : Fin (n : ℕ),
      (TiltedIsing.columnHeight σ ((x.val : ℕ), y) -
        TiltedIsing.columnHeight σ ((x.val : ℕ) + 1, y)).toNat) = Θ₁ := by
  calc
    (∑ x : Fin (n : ℕ),
        (TiltedIsing.columnHeight σ ((x.val : ℕ), y) -
          TiltedIsing.columnHeight σ ((x.val : ℕ) + 1, y)).toNat) =
      ∑ x ∈ Finset.range (n : ℕ),
        (TiltedIsing.columnHeight σ ((x : ℕ), y) -
          TiltedIsing.columnHeight σ ((x : ℕ) + 1, y)).toNat := by
          exact Fin.sum_univ_eq_sum_range (fun x : ℕ =>
            (TiltedIsing.columnHeight σ ((x : ℕ), y) -
              TiltedIsing.columnHeight σ ((x : ℕ) + 1, y)).toNat) (n : ℕ)
    _ = Θ₁ := areaHeight_sumX n Θ₁ Θ₂ M σ hσ hgraph hends hmono y

private theorem areaHeight_sumYFin (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 1 σ) (x : ℤ) :
    (∑ y : Fin (n : ℕ),
      (TiltedIsing.columnHeight σ (x, (y.val : ℕ)) -
        TiltedIsing.columnHeight σ (x, (y.val : ℕ) + 1)).toNat) = Θ₂ := by
  calc
    (∑ y : Fin (n : ℕ),
        (TiltedIsing.columnHeight σ (x, (y.val : ℕ)) -
          TiltedIsing.columnHeight σ (x, (y.val : ℕ) + 1)).toNat) =
      ∑ y ∈ Finset.range (n : ℕ),
        (TiltedIsing.columnHeight σ (x, (y : ℕ)) -
          TiltedIsing.columnHeight σ (x, (y : ℕ) + 1)).toNat := by
          exact Fin.sum_univ_eq_sum_range (fun y : ℕ =>
            (TiltedIsing.columnHeight σ (x, (y : ℕ)) -
              TiltedIsing.columnHeight σ (x, (y : ℕ) + 1)).toNat) (n : ℕ)
    _ = Θ₂ := areaHeight_sumY n Θ₁ Θ₂ M σ hσ hgraph hends hmono x

private theorem areaBonds_ncard_eq_orientationSums (n : ℕ+) (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (h0 : AntitoneIn 0 σ) (h1 : AntitoneIn 1 σ) :
    (areaBonds n σ).ncard =
      (∑ u : AreaCell n, (areaCellBonds σ 0 u).ncard) +
      (∑ u : AreaCell n, (areaCellBonds σ 1 u).ncard) +
      (∑ u : AreaCell n, (areaCellBonds σ 2 u).ncard) := by
  classical
  rw [areaBonds_ncard_eq_finsum n σ hgraph hends h0 h1]
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  rw [Fin.sum_univ_three]
  rfl

private theorem areaBonds_ncard_eq_sectorArea (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : IsMonotoneSurface σ) :
    (areaBonds n σ).ncard = sectorArea n Θ₁ Θ₂ := by
  classical
  rcases hmono with ⟨h0, h1, h2⟩
  have hcounts := areaBonds_ncard_eq_orientationSums n σ hgraph hends h0 h1
  have hx :
      (∑ u : AreaCell n, (areaCellBonds σ 0 u).ncard) = (n : ℕ) * (Θ₁ : ℕ) := by
    simp_rw [areaCellBonds_ncard_zero σ hgraph hends h0]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc
      (∑ y : Fin (n : ℕ), ∑ x : Fin (n : ℕ),
          (TiltedIsing.columnHeight σ ((x.val : ℕ), (y.val : ℕ)) -
            TiltedIsing.columnHeight σ ((x.val : ℕ) + 1, (y.val : ℕ))).toNat) =
        ∑ y : Fin (n : ℕ), (Θ₁ : ℕ) := by
          apply Finset.sum_congr rfl
          intro y hy
          exact areaHeight_sumXFin n Θ₁ Θ₂ M σ hσ hgraph hends h0 (y.val : ℤ)
      _ = (n : ℕ) * (Θ₁ : ℕ) := by simp
  have hy :
      (∑ u : AreaCell n, (areaCellBonds σ 1 u).ncard) = (n : ℕ) * (Θ₂ : ℕ) := by
    simp_rw [areaCellBonds_ncard_one σ hgraph hends h1]
    rw [Fintype.sum_prod_type]
    calc
      (∑ x : Fin (n : ℕ), ∑ y : Fin (n : ℕ),
          (TiltedIsing.columnHeight σ ((x.val : ℕ), (y.val : ℕ)) -
            TiltedIsing.columnHeight σ ((x.val : ℕ), (y.val : ℕ) + 1)).toNat) =
        ∑ x : Fin (n : ℕ), (Θ₂ : ℕ) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact areaHeight_sumYFin n Θ₁ Θ₂ M σ hσ hgraph hends h1 (x.val : ℤ)
      _ = (n : ℕ) * (Θ₂ : ℕ) := by simp
  have hz :
      (∑ u : AreaCell n, (areaCellBonds σ 2 u).ncard) = (n : ℕ) ^ 2 := by
    simp [areaCellBonds_ncard_two σ hgraph, AreaCell, Fintype.sum_prod_type, pow_two]
  rw [hcounts, hx, hy, hz, sectorArea]
  ring

private theorem isingEnergy_eq_areaBonds (n : ℕ+) (σ : Cube → Bool) :
    TiltedIsing.isingEnergy n σ = (areaBonds n σ).ncard := by
  unfold TiltedIsing.isingEnergy areaBonds
  congr 1

/-- Every monotone surface in the fixed tilted sector has the same reference area
(Definition 2.3 [`def:image-law`]). The three bond orientations contribute respectively the
two prescribed slope totals and one vertical crossing per transverse cell. -/
theorem imageLaw_sectorArea (n Θ₁ Θ₂ : ℕ+)
    (σ : IsingTorusConfig n Θ₁ Θ₂)
    (hmono : IsMonotoneSurface σ.1) :
    TiltedIsing.isingEnergy n σ.1 = sectorArea n Θ₁ Θ₂ := by
  let M := ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊
  have hends := TiltedIsing.Impl.Tetris.hasFiberEnds_of_tiltedConfigs
    n Θ₁ Θ₂ M σ.1 σ.2
  have hgraph : IsGraphConfiguration σ.1 := by
    have hgraphT := tetris_vertical_graph σ.1 (hends 2)
    have hfix := tetris_eq_self_of_antitone 2 σ.1 (hends 2) hmono.2.2
    rw [hfix] at hgraphT
    exact hgraphT
  rw [isingEnergy_eq_areaBonds]
  exact areaBonds_ncard_eq_sectorArea n Θ₁ Θ₂ M σ.1 σ.2 hgraph (hends 2) hmono

private theorem ground_disagreement_finite (ω ν : ℤ → Bool)
    (hω : HasEnds ω) (hν : HasEnds ν) : ({z : ℤ | ω z ≠ ν z}).Finite := by
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := hω
  obtain ⟨⟨C, hC⟩, ⟨D, hD⟩⟩ := hν
  apply (Set.finite_Ico (min A C) (max B D)).subset
  intro z hz
  constructor
  · by_contra hn
    have h₁ := hA z (lt_of_lt_of_le (lt_of_not_ge hn) (min_le_left _ _))
    have h₂ := hC z (lt_of_lt_of_le (lt_of_not_ge hn) (min_le_right _ _))
    exact hz (h₁.trans h₂.symm)
  · by_contra hn
    have h₁ := hB z (le_trans (le_max_left _ _) (le_of_not_gt hn))
    have h₂ := hD z (le_trans (le_max_right _ _) (le_of_not_gt hn))
    exact hz (h₁.trans h₂.symm)

private theorem ground_areaCellBonds_finite (σ : Cube → Bool)
    (hends : HasFiberEnds 2 σ) {n : ℕ+} (i : Fin 3) (u : AreaCell n) :
    (areaCellBonds σ i u).Finite := by
  classical
  have hpositions : (areaCellBondPositions σ i u).Finite := by
    fin_cases i
    · change (areaCellBondPositions σ 0 u).Finite
      rw [show areaCellBondPositions σ 0 u =
        {z | fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ), 0) z ≠
          fiber 2 σ ((u.1 : ℕ) + 1, (u.2 : ℕ), 0) z} by
          ext z <;> simp [areaCellBondPositions, areaCube, fiber, stepCube,
            setCubeCoord, cubeCoord]]
      exact ground_disagreement_finite _ _ (hends _) (hends _)
    · change (areaCellBondPositions σ 1 u).Finite
      rw [show areaCellBondPositions σ 1 u =
        {z | fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ), 0) z ≠
          fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ) + 1, 0) z} by
          ext z <;> simp [areaCellBondPositions, areaCube, fiber, stepCube,
            setCubeCoord, cubeCoord]]
      exact ground_disagreement_finite _ _ (hends _) (hends _)
    · change (areaCellBondPositions σ 2 u).Finite
      rw [show areaCellBondPositions σ 2 u =
        fiberDisagreements (fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ), 0)) by
          ext z <;> rfl]
      exact (fiber_disagreements_odd _ (hends _)).1
  exact hpositions.image _

private theorem ground_areaBonds_ncard_eq_orientationSums (n : ℕ+) (σ : Cube → Bool)
    (hends : HasFiberEnds 2 σ) :
    (areaBonds n σ).ncard =
      (∑ u : AreaCell n, (areaCellBonds σ 0 u).ncard) +
      (∑ u : AreaCell n, (areaCellBonds σ 1 u).ncard) +
      (∑ u : AreaCell n, (areaCellBonds σ 2 u).ncard) := by
  classical
  rw [areaBonds_eq_iUnion]
  change (⋃ q : AreaBondIndex n, areaCellBonds σ q.1 q.2).ncard = _
  calc
    _ = ∑ᶠ q : AreaBondIndex n, (areaCellBonds σ q.1 q.2).ncard :=
      Set.ncard_iUnion_of_finite
        (fun q => ground_areaCellBonds_finite σ hends q.1 q.2)
        (areaBondsByIndex_pairwiseDisjoint n σ)
    _ = (∑ u : AreaCell n, (areaCellBonds σ 0 u).ncard) +
        (∑ u : AreaCell n, (areaCellBonds σ 1 u).ncard) +
        (∑ u : AreaCell n, (areaCellBonds σ 2 u).ncard) := by
      simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
      rw [Fin.sum_univ_three]

private theorem ground_areaCellBonds_ncard_eq_positions (σ : Cube → Bool)
    {n : ℕ+} (i : Fin 3) (u : AreaCell n) :
    (areaCellBonds σ i u).ncard = (areaCellBondPositions σ i u).ncard := by
  classical
  rw [areaCellBonds, Set.ncard_image_of_injective _ (by
    intro z z' hz
    exact congrArg (fun p : Bond => p.1.2.2) hz)]

private theorem ground_areaCellBonds_horizontal_lower (σ : Cube → Bool)
    (hends : HasFiberEnds 2 σ) {n : ℕ+} (u : AreaCell n) :
    Int.natAbs
        (charge (fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ), 0)) -
          charge (fiber 2 σ ((u.1 : ℕ) + 1, (u.2 : ℕ), 0))) ≤
      (areaCellBonds σ 0 u).ncard := by
  have hpos : areaCellBondPositions σ 0 u =
      {z | fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ), 0) z ≠
        fiber 2 σ ((u.1 : ℕ) + 1, (u.2 : ℕ), 0) z} := by
    ext z <;> simp [areaCellBondPositions, areaCube, fiber, stepCube,
      setCubeCoord, cubeCoord]
  rw [ground_areaCellBonds_ncard_eq_positions, hpos]
  exact (sorted_transverse_disagreements
    (fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ), 0))
    (fiber 2 σ ((u.1 : ℕ) + 1, (u.2 : ℕ), 0)) (hends _) (hends _)).2

private theorem ground_areaCellBonds_horizontal_lower₂ (σ : Cube → Bool)
    (hends : HasFiberEnds 2 σ) {n : ℕ+} (u : AreaCell n) :
    Int.natAbs
        (charge (fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ), 0)) -
          charge (fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ) + 1, 0))) ≤
      (areaCellBonds σ 1 u).ncard := by
  have hpos : areaCellBondPositions σ 1 u =
      {z | fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ), 0) z ≠
        fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ) + 1, 0) z} := by
    ext z <;> simp [areaCellBondPositions, areaCube, fiber, stepCube,
      setCubeCoord, cubeCoord]
  rw [ground_areaCellBonds_ncard_eq_positions, hpos]
  exact (sorted_transverse_disagreements
    (fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ), 0))
    (fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ) + 1, 0)) (hends _) (hends _)).2

private theorem ground_areaCellBonds_vertical_lower (σ : Cube → Bool)
    (hends : HasFiberEnds 2 σ) {n : ℕ+} (u : AreaCell n) :
    1 ≤ (areaCellBonds σ 2 u).ncard := by
  rw [ground_areaCellBonds_ncard_eq_positions, show areaCellBondPositions σ 2 u =
    fiberDisagreements (fiber 2 σ ((u.1 : ℕ), (u.2 : ℕ), 0)) by ext z <;> rfl]
  exact (fiber_disagreements_odd _ (hends _)).2.2

private noncomputable def groundCharge (σ : Cube → Bool) (x : ℤ × ℤ) : ℤ :=
  charge (fiber 2 σ (x.1, x.2, 0))

private theorem groundCharge_shift₁ (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (x y : ℤ) :
    groundCharge σ (x + (n : ℕ), y) = groundCharge σ (x, y) - (Θ₁ : ℕ) := by
  let ω := fiber 2 σ (x, y, 0)
  have hends := TiltedIsing.Impl.Tetris.hasFiberEnds_of_tiltedConfigs
    n Θ₁ Θ₂ M σ hσ 2 (x, y, 0)
  have hseq : fiber 2 σ (x + (n : ℕ), y, 0) =
      fun z => ω (z + (Θ₁ : ℕ)) := by
    funext z
    change σ (x + (n : ℕ), y, z) = σ (x, y, z + (Θ₁ : ℕ))
    simpa using (hσ.1 (x, y, z + (Θ₁ : ℕ))).1
  have hshift := charge_shift ω hends (-(Θ₁ : ℕ))
  change charge (fiber 2 σ (x + (n : ℕ), y, 0)) = _
  rw [hseq]
  change charge (fun z => ω (z + (Θ₁ : ℕ))) = charge ω - (Θ₁ : ℕ)
  simpa [sub_eq_add_neg] using hshift

private theorem groundCharge_shift₂ (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (x y : ℤ) :
    groundCharge σ (x, y + (n : ℕ)) = groundCharge σ (x, y) - (Θ₂ : ℕ) := by
  let ω := fiber 2 σ (x, y, 0)
  have hends := TiltedIsing.Impl.Tetris.hasFiberEnds_of_tiltedConfigs
    n Θ₁ Θ₂ M σ hσ 2 (x, y, 0)
  have hseq : fiber 2 σ (x, y + (n : ℕ), 0) =
      fun z => ω (z + (Θ₂ : ℕ)) := by
    funext z
    change σ (x, y + (n : ℕ), z) = σ (x, y, z + (Θ₂ : ℕ))
    simpa using (hσ.1 (x, y, z + (Θ₂ : ℕ))).2
  have hshift := charge_shift ω hends (-(Θ₂ : ℕ))
  change charge (fiber 2 σ (x, y + (n : ℕ), 0)) = _
  rw [hseq]
  change charge (fun z => ω (z + (Θ₂ : ℕ))) = charge ω - (Θ₂ : ℕ)
  simpa [sub_eq_add_neg] using hshift

private theorem ground_signedVariationX_row (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (y : ℤ) :
    ∑ x : Fin (n : ℕ),
      (groundCharge σ ((x.val : ℕ), y) -
        groundCharge σ ((x.val : ℕ) + 1, y)) = (Θ₁ : ℤ) := by
  let H : ℕ → ℤ := fun x => groundCharge σ ((x : ℕ), y)
  calc
    _ = ∑ x ∈ Finset.range (n : ℕ), (H x - H (x + 1)) := by
      exact Fin.sum_univ_eq_sum_range (fun x => H x - H (x + 1)) (n : ℕ)
    _ = H 0 - H (n : ℕ) := sum_range_adjacent_sub H (n : ℕ)
    _ = (Θ₁ : ℤ) := by
      have hshift := groundCharge_shift₁ n Θ₁ Θ₂ M σ hσ 0 y
      have hperiod : groundCharge σ ((n : ℕ), y) =
          groundCharge σ (0, y) - (Θ₁ : ℕ) := by simpa using hshift
      change groundCharge σ (0, y) - groundCharge σ ((n : ℕ), y) = (Θ₁ : ℤ)
      rw [hperiod]
      omega

private theorem ground_signedVariationY_row (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (x : ℤ) :
    ∑ y : Fin (n : ℕ),
      (groundCharge σ (x, (y.val : ℕ)) -
        groundCharge σ (x, (y.val : ℕ) + 1)) = (Θ₂ : ℤ) := by
  let H : ℕ → ℤ := fun y => groundCharge σ (x, (y : ℕ))
  calc
    _ = ∑ y ∈ Finset.range (n : ℕ), (H y - H (y + 1)) := by
      exact Fin.sum_univ_eq_sum_range (fun y => H y - H (y + 1)) (n : ℕ)
    _ = H 0 - H (n : ℕ) := sum_range_adjacent_sub H (n : ℕ)
    _ = (Θ₂ : ℤ) := by
      have hshift := groundCharge_shift₂ n Θ₁ Θ₂ M σ hσ x 0
      have hperiod : groundCharge σ (x, (n : ℕ)) =
          groundCharge σ (x, 0) - (Θ₂ : ℕ) := by simpa using hshift
      change groundCharge σ (x, 0) - groundCharge σ (x, (n : ℕ)) = (Θ₂ : ℤ)
      rw [hperiod]
      omega

private theorem ground_signedVariationX (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    ∑ u : AreaCell n,
      (groundCharge σ ((u.1.val : ℕ), (u.2.val : ℕ)) -
        groundCharge σ ((u.1.val : ℕ) + 1, (u.2.val : ℕ))) =
      (n : ℤ) * (Θ₁ : ℕ) := by
  rw [Fintype.sum_prod_type]
  simp only [AreaCell]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y : Fin (n : ℕ), (Θ₁ : ℤ) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact ground_signedVariationX_row n Θ₁ Θ₂ M σ hσ y.val
    _ = (n : ℤ) * (Θ₁ : ℕ) := by simp

private theorem ground_signedVariationY (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    ∑ u : AreaCell n,
      (groundCharge σ ((u.1.val : ℕ), (u.2.val : ℕ)) -
        groundCharge σ ((u.1.val : ℕ), (u.2.val : ℕ) + 1)) =
      (n : ℤ) * (Θ₂ : ℕ) := by
  rw [Fintype.sum_prod_type]
  simp only [AreaCell]
  calc
    _ = ∑ x : Fin (n : ℕ), (Θ₂ : ℤ) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact ground_signedVariationY_row n Θ₁ Θ₂ M σ hσ x.val
    _ = (n : ℤ) * (Θ₂ : ℕ) := by simp

private theorem ground_nonneg_of_abs_sum_eq {α : Type*} (s : Finset α)
    (f : α → ℤ) (hs : (∑ i ∈ s, (Int.natAbs (f i) : ℤ)) = ∑ i ∈ s, f i) :
    ∀ i ∈ s, 0 ≤ f i := by
  classical
  intro a ha
  by_contra hnot
  have hneg : f a < 0 := lt_of_not_ge hnot
  have hbad : f a < (Int.natAbs (f a) : ℤ) := by
    rw [Int.natCast_natAbs, abs_of_neg hneg]
    omega
  have hrest : (∑ i ∈ s.erase a, f i) ≤
      ∑ i ∈ s.erase a, (Int.natAbs (f i) : ℤ) :=
    Finset.sum_le_sum (fun i hi => by
      by_cases hnonneg : 0 ≤ f i
      · rw [Int.natCast_natAbs, abs_of_nonneg hnonneg]
      · rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hnonneg)]
        omega)
  rw [← Finset.sum_erase_add s _ ha, ← Finset.sum_erase_add s _ ha] at hs
  have hstrict := add_lt_add_of_le_of_lt hrest hbad
  omega

private theorem ground_absVariationX (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (y : ℤ) :
    Θ₁ ≤ ∑ x : Fin (n : ℕ),
      Int.natAbs (groundCharge σ ((x.val : ℕ), y) -
        groundCharge σ ((x.val : ℕ) + 1, y)) := by
  let H : ℕ → ℤ := fun x => groundCharge σ ((x : ℕ), y)
  have hsum : (∑ x : Fin (n : ℕ),
      (groundCharge σ ((x.val : ℕ), y) -
        groundCharge σ ((x.val : ℕ) + 1, y))) = (Θ₁ : ℤ) := by
    calc
      _ = ∑ x ∈ Finset.range (n : ℕ), (H x - H (x + 1)) := by
        exact Fin.sum_univ_eq_sum_range (fun x => H x - H (x + 1)) (n : ℕ)
      _ = H 0 - H (n : ℕ) := sum_range_adjacent_sub H (n : ℕ)
      _ = (Θ₁ : ℤ) := by
        have hshift := groundCharge_shift₁ n Θ₁ Θ₂ M σ hσ 0 y
        have hperiod : groundCharge σ ((n : ℕ), y) =
            groundCharge σ (0, y) - (Θ₁ : ℕ) := by simpa using hshift
        change groundCharge σ (0, y) - groundCharge σ ((n : ℕ), y) = (Θ₁ : ℤ)
        rw [hperiod]
        omega
  have habs := Int.natAbs_sum_le Finset.univ (fun x : Fin (n : ℕ) =>
    groundCharge σ ((x.val : ℕ), y) - groundCharge σ ((x.val : ℕ) + 1, y))
  rw [hsum] at habs
  exact_mod_cast habs

private theorem ground_absVariationY (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (x : ℤ) :
    Θ₂ ≤ ∑ y : Fin (n : ℕ),
      Int.natAbs (groundCharge σ (x, (y.val : ℕ)) -
        groundCharge σ (x, (y.val : ℕ) + 1)) := by
  let H : ℕ → ℤ := fun y => groundCharge σ (x, (y : ℕ))
  have hsum : (∑ y : Fin (n : ℕ),
      (groundCharge σ (x, (y.val : ℕ)) -
        groundCharge σ (x, (y.val : ℕ) + 1))) = (Θ₂ : ℤ) := by
    calc
      _ = ∑ y ∈ Finset.range (n : ℕ), (H y - H (y + 1)) := by
        exact Fin.sum_univ_eq_sum_range (fun y => H y - H (y + 1)) (n : ℕ)
      _ = H 0 - H (n : ℕ) := sum_range_adjacent_sub H (n : ℕ)
      _ = (Θ₂ : ℤ) := by
        have hshift := groundCharge_shift₂ n Θ₁ Θ₂ M σ hσ x 0
        have hperiod : groundCharge σ (x, (n : ℕ)) =
            groundCharge σ (x, 0) - (Θ₂ : ℕ) := by simpa using hshift
        change groundCharge σ (x, 0) - groundCharge σ (x, (n : ℕ)) = (Θ₂ : ℤ)
        rw [hperiod]
        omega
  have habs := Int.natAbs_sum_le Finset.univ (fun y : Fin (n : ℕ) =>
    groundCharge σ (x, (y.val : ℕ)) - groundCharge σ (x, (y.val : ℕ) + 1))
  rw [hsum] at habs
  exact_mod_cast habs

private theorem ground_absVariationX_all (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    (n : ℕ) * (Θ₁ : ℕ) ≤
      ∑ u : AreaCell n, Int.natAbs
        (groundCharge σ ((u.1.val : ℕ), (u.2.val : ℕ)) -
          groundCharge σ ((u.1.val : ℕ) + 1, (u.2.val : ℕ))) := by
  rw [Fintype.sum_prod_type]
  simp only [AreaCell]
  rw [Finset.sum_comm]
  calc
    (n : ℕ) * (Θ₁ : ℕ) = ∑ y : Fin (n : ℕ), (Θ₁ : ℕ) := by simp
    _ ≤ ∑ y : Fin (n : ℕ), ∑ x : Fin (n : ℕ),
        Int.natAbs (groundCharge σ ((x.val : ℕ), (y.val : ℕ)) -
          groundCharge σ ((x.val : ℕ) + 1, (y.val : ℕ))) :=
      Finset.sum_le_sum (fun y _ => ground_absVariationX n Θ₁ Θ₂ M σ hσ y.val)

private theorem ground_absVariationY_all (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    (n : ℕ) * (Θ₂ : ℕ) ≤
      ∑ u : AreaCell n, Int.natAbs
        (groundCharge σ ((u.1.val : ℕ), (u.2.val : ℕ)) -
          groundCharge σ ((u.1.val : ℕ), (u.2.val : ℕ) + 1)) := by
  rw [Fintype.sum_prod_type]
  simp only [AreaCell]
  calc
    (n : ℕ) * (Θ₂ : ℕ) = ∑ x : Fin (n : ℕ), (Θ₂ : ℕ) := by simp
    _ ≤ ∑ x : Fin (n : ℕ), ∑ y : Fin (n : ℕ),
        Int.natAbs (groundCharge σ ((x.val : ℕ), (y.val : ℕ)) -
          groundCharge σ ((x.val : ℕ), (y.val : ℕ) + 1)) :=
      Finset.sum_le_sum (fun x _ => ground_absVariationY n Θ₁ Θ₂ M σ hσ x.val)

private theorem imageLaw_energy_lower_components (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    (n : ℕ) * (Θ₁ : ℕ) ≤
        ∑ u : AreaCell n, (areaCellBonds σ 0 u).ncard ∧
      (n : ℕ) * (Θ₂ : ℕ) ≤
        ∑ u : AreaCell n, (areaCellBonds σ 1 u).ncard ∧
      (n : ℕ) ^ 2 ≤ ∑ u : AreaCell n, (areaCellBonds σ 2 u).ncard := by
  classical
  let hends := TiltedIsing.Impl.Tetris.hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ
  have hx : (n : ℕ) * (Θ₁ : ℕ) ≤
      ∑ u : AreaCell n, (areaCellBonds σ 0 u).ncard := by
    calc
      (n : ℕ) * (Θ₁ : ℕ) ≤
          ∑ u : AreaCell n, Int.natAbs
            (groundCharge σ ((u.1.val : ℕ), (u.2.val : ℕ)) -
              groundCharge σ ((u.1.val : ℕ) + 1, (u.2.val : ℕ))) := by
        rw [Fintype.sum_prod_type]
        simp only [AreaCell]
        rw [Finset.sum_comm]
        calc
          (n : ℕ) * (Θ₁ : ℕ) = ∑ y : Fin (n : ℕ), (Θ₁ : ℕ) := by simp
          _ ≤ ∑ y : Fin (n : ℕ), ∑ x : Fin (n : ℕ),
              Int.natAbs (groundCharge σ ((x.val : ℕ), (y.val : ℕ)) -
                groundCharge σ ((x.val : ℕ) + 1, (y.val : ℕ))) :=
            Finset.sum_le_sum (fun y _ => ground_absVariationX n Θ₁ Θ₂ M σ hσ y.val)
      _ ≤ ∑ u : AreaCell n, (areaCellBonds σ 0 u).ncard :=
        Finset.sum_le_sum (fun u _ => ground_areaCellBonds_horizontal_lower σ (hends 2) u)
  have hy : (n : ℕ) * (Θ₂ : ℕ) ≤
      ∑ u : AreaCell n, (areaCellBonds σ 1 u).ncard := by
    calc
      (n : ℕ) * (Θ₂ : ℕ) ≤
          ∑ u : AreaCell n, Int.natAbs
            (groundCharge σ ((u.1.val : ℕ), (u.2.val : ℕ)) -
              groundCharge σ ((u.1.val : ℕ), (u.2.val : ℕ) + 1)) := by
        rw [Fintype.sum_prod_type]
        simp only [AreaCell]
        calc
          (n : ℕ) * (Θ₂ : ℕ) = ∑ x : Fin (n : ℕ), (Θ₂ : ℕ) := by simp
          _ ≤ ∑ x : Fin (n : ℕ), ∑ y : Fin (n : ℕ),
              Int.natAbs (groundCharge σ ((x.val : ℕ), (y.val : ℕ)) -
                groundCharge σ ((x.val : ℕ), (y.val : ℕ) + 1)) :=
            Finset.sum_le_sum (fun x _ => ground_absVariationY n Θ₁ Θ₂ M σ hσ x.val)
      _ ≤ ∑ u : AreaCell n, (areaCellBonds σ 1 u).ncard :=
        Finset.sum_le_sum (fun u _ => ground_areaCellBonds_horizontal_lower₂ σ (hends 2) u)
  have hz : (n : ℕ) ^ 2 ≤ ∑ u : AreaCell n, (areaCellBonds σ 2 u).ncard := by
    calc
      (n : ℕ) ^ 2 = ∑ u : AreaCell n, 1 := by simp [AreaCell, pow_two]
      _ ≤ ∑ u : AreaCell n, (areaCellBonds σ 2 u).ncard :=
        Finset.sum_le_sum (fun u _ => ground_areaCellBonds_vertical_lower σ (hends 2) u)
  exact ⟨hx, hy, hz⟩

private theorem imageLaw_energy_lower_bound (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    sectorArea n Θ₁ Θ₂ ≤ TiltedIsing.isingEnergy n σ := by
  classical
  have hends := TiltedIsing.Impl.Tetris.hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ
  have ⟨hx, hy, hz⟩ := imageLaw_energy_lower_components n Θ₁ Θ₂ M σ hσ
  rw [isingEnergy_eq_areaBonds,
    ground_areaBonds_ncard_eq_orientationSums n σ (hends 2), sectorArea]
  omega

private theorem ground_eq_one_of_sum_eq_card {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (hf : ∀ a ∈ s, 1 ≤ f a)
    (hsum : ∑ a ∈ s, f a = s.card) : ∀ a ∈ s, f a = 1 := by
  intro a ha
  by_contra hne
  have hfa := hf a ha
  have htwo : 2 ≤ f a := by omega
  have hrest : (s.erase a).card ≤ ∑ b ∈ s.erase a, f b := by
    calc
      (s.erase a).card = ∑ b ∈ s.erase a, 1 := by simp
      _ ≤ ∑ b ∈ s.erase a, f b :=
        Finset.sum_le_sum (fun b hb => hf b (Finset.mem_of_mem_erase hb))
  have hcard : s.card = (s.erase a).card + 1 := by
    rw [Finset.card_erase_of_mem ha]
    have hcardpos : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have hsplit := Finset.sum_erase_add s f ha
  rw [hsum] at hsplit
  omega

private theorem ground_antitone_of_one_disagreement (ω : ℤ → Bool)
    (hends : HasEnds ω) (hcard : (fiberDisagreements ω).ncard = 1) : Antitone ω := by
  apply antitone_int_of_succ_le
  intro z
  by_contra hnot
  have hbad : ω z = false ∧ ω (z + 1) = true := by
    cases h₀ : ω z <;> cases h₁ : ω (z + 1) <;> simp_all
  obtain ⟨⟨L, hL⟩, _⟩ := hends
  by_cases hzL : z < L
  · have htrue := hL z hzL
    rw [hbad.1] at htrue
    cases htrue
  · have hLz : L ≤ z := le_of_not_gt hzL
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard
    have hmem : z ∈ fiberDisagreements ω := by
      simp [fiberDisagreements, hbad.1, hbad.2]
    have hwz : w = z := by
      have hzw : z = w := by simpa [hw] using hmem
      exact hzw.symm
    have hstep (k : ℤ) (hk : k < z) : ω k = ω (k + 1) := by
      have hnotmem : k ∉ fiberDisagreements ω := by
        rw [hw]
        simp only [Set.mem_singleton_iff]
        intro hkw
        omega
      by_contra hneq
      exact hnotmem (by simpa [fiberDisagreements] using hneq)
    have hbase : ω L = true := by
      have h := hstep (L - 1) (by omega)
      rw [hL (L - 1) (by omega)] at h
      simpa using h.symm
    have hwalk : ω z = true :=
      Int.leInduction (m := L) (motive := fun k _ => k ≤ z → ω k = true)
        (by intro _; exact hbase)
        (by
          intro k hk ih hkz
          have hprevious := ih (by omega)
          rw [hstep k (by omega)] at hprevious
          exact hprevious)
        z hLz (le_rfl)
    rw [hbad.1] at hwalk
    cases hwalk

private theorem ground_areaRepresentative (n Θ₁ Θ₂ : ℕ+)
    (c : Cube) :
    ∃ u : AreaCell n, ∃ z : ℤ,
      TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (c - areaCube u z) := by
  rcases c with ⟨x, y, z⟩
  have hn : (0 : ℤ) < (n : ℕ) := by positivity
  have hx0 : 0 ≤ x % (n : ℕ) := Int.emod_nonneg _ (by positivity)
  have hxn : x % (n : ℕ) < (n : ℕ) := Int.emod_lt_of_pos _ hn
  have hy0 : 0 ≤ y % (n : ℕ) := Int.emod_nonneg _ (by positivity)
  have hyn : y % (n : ℕ) < (n : ℕ) := Int.emod_lt_of_pos _ hn
  have hxNat : (x % (n : ℕ)).toNat < (n : ℕ) := by
    have hcast : ((x % (n : ℕ)).toNat : ℤ) = x % (n : ℕ) :=
      Int.toNat_of_nonneg hx0
    have hlt : ((x % (n : ℕ)).toNat : ℤ) < (n : ℕ) := by rw [hcast]; exact hxn
    exact_mod_cast hlt
  have hyNat : (y % (n : ℕ)).toNat < (n : ℕ) := by
    have hcast : ((y % (n : ℕ)).toNat : ℤ) = y % (n : ℕ) :=
      Int.toNat_of_nonneg hy0
    have hlt : ((y % (n : ℕ)).toNat : ℤ) < (n : ℕ) := by rw [hcast]; exact hyn
    exact_mod_cast hlt
  let u : AreaCell n :=
    (⟨(x % (n : ℕ)).toNat, hxNat⟩, ⟨(y % (n : ℕ)).toNat, hyNat⟩)
  let k := x / (n : ℕ)
  let l := y / (n : ℕ)
  let z₀ := z + k * (Θ₁ : ℕ) + l * (Θ₂ : ℕ)
  have hxcast : ((u.1.val : ℕ) : ℤ) = x % (n : ℕ) := by
    simp [u, Int.toNat_of_nonneg hx0]
  have hycast : ((u.2.val : ℕ) : ℤ) = y % (n : ℕ) := by
    simp [u, Int.toNat_of_nonneg hy0]
  have hxdec : x = (u.1.val : ℕ) + k * (n : ℕ) := by
    have h := Int.emod_add_mul_ediv x (n : ℕ)
    rw [← hxcast] at h
    dsimp [k]
    calc
      x = (u.1.val : ℕ) + (n : ℕ) * (x / (n : ℕ)) := h.symm
      _ = (u.1.val : ℕ) + (x / (n : ℕ)) * (n : ℕ) := by ring
  have hydec : y = (u.2.val : ℕ) + l * (n : ℕ) := by
    have h := Int.emod_add_mul_ediv y (n : ℕ)
    rw [← hycast] at h
    dsimp [l]
    calc
      y = (u.2.val : ℕ) + (n : ℕ) * (y / (n : ℕ)) := h.symm
      _ = (u.2.val : ℕ) + (y / (n : ℕ)) * (n : ℕ) := by ring
  refine ⟨u, z₀, k, l, ?_⟩
  apply Prod.ext
  · dsimp [areaCube]
    rw [hxdec]
    ring
  · apply Prod.ext
    · dsimp [areaCube]
      rw [hydec]
      ring
    · dsimp [areaCube, z₀]
      ring

private theorem ground_extend_baseDirection (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (i : Fin 3) (hbase : ∀ u : AreaCell n, ∀ z : ℤ,
      σ (stepCube (areaCube u z) i) ≤ σ (areaCube u z)) : AntitoneIn i σ := by
  intro c
  obtain ⟨u, z, hperiod⟩ := ground_areaRepresentative n Θ₁ Θ₂ c
  have hcurrent := TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M σ hσ
    (c := areaCube u z) (d := c) hperiod
  have hstepPeriod : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
      (stepCube c i - stepCube (areaCube u z) i) := by
    have hstep : stepCube c i - stepCube (areaCube u z) i = c - areaCube u z := by
      rw [stepCube_eq_add_unitVec, stepCube_eq_add_unitVec]
      abel
    rw [hstep]
    exact hperiod
  have hnext := TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M σ hσ
    (c := stepCube (areaCube u z) i) (d := stepCube c i) hstepPeriod
  calc
    σ (stepCube c i) = σ (stepCube (areaCube u z) i) := hnext.symm
    _ ≤ σ (areaCube u z) := hbase u z
    _ = σ c := hcurrent

private theorem ground_extend_baseAntitone (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hbase : ∀ u : AreaCell n, ∀ z : ℤ, ∀ i : Fin 3,
      σ (stepCube (areaCube u z) i) ≤ σ (areaCube u z)) :
    IsMonotoneSurface σ := by
  exact ⟨ground_extend_baseDirection n Θ₁ Θ₂ M σ hσ 0 (fun u z => hbase u z 0),
    ground_extend_baseDirection n Θ₁ Θ₂ M σ hσ 1 (fun u z => hbase u z 1),
    ground_extend_baseDirection n Θ₁ Θ₂ M σ hσ 2 (fun u z => hbase u z 2)⟩

private theorem ground_graph_of_antitone_vertical (σ : Cube → Bool)
    (hends : HasFiberEnds 2 σ) (hmono : AntitoneIn 2 σ) : IsGraphConfiguration σ := by
  intro x z
  let ω := fiber 2 σ (x.1, x.2, 0)
  have hω : HasEnds ω := hends (x.1, x.2, 0)
  have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hk := hmono (x.1, x.2, k)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
  have heq := sorted_unique ω hω ω hω hanti rfl
  have hcol : charge ω = TiltedIsing.columnHeight σ x := by
    simpa [ω] using charge_column_eq_columnHeight σ x
  simpa [ω, fiber, setCubeCoord, sorted, hcol] using congrFun heq z

private theorem imageLaw_monotone_of_energy_eq (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hE : TiltedIsing.isingEnergy n σ = sectorArea n Θ₁ Θ₂) :
    IsMonotoneSurface σ := by
  classical
  let hends := TiltedIsing.Impl.Tetris.hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ
  let A : ℕ := ∑ u : AreaCell n, (areaCellBonds σ 0 u).ncard
  let B : ℕ := ∑ u : AreaCell n, (areaCellBonds σ 1 u).ncard
  let C : ℕ := ∑ u : AreaCell n, (areaCellBonds σ 2 u).ncard
  have htotal : A + B + C = (n : ℕ) ^ 2 + (n : ℕ) * (Θ₁ : ℕ) +
      (n : ℕ) * (Θ₂ : ℕ) := by
    calc
      A + B + C = (areaBonds n σ).ncard := by
        exact (ground_areaBonds_ncard_eq_orientationSums n σ (hends 2)).symm
      _ = TiltedIsing.isingEnergy n σ := (isingEnergy_eq_areaBonds n σ).symm
      _ = sectorArea n Θ₁ Θ₂ := hE
      _ = (n : ℕ) ^ 2 + (n : ℕ) * (Θ₁ : ℕ) + (n : ℕ) * (Θ₂ : ℕ) := rfl
  have hlower := imageLaw_energy_lower_components n Θ₁ Θ₂ M σ hσ
  have hA : A = (n : ℕ) * (Θ₁ : ℕ) := by
    have h := hlower.1
    omega
  have hB : B = (n : ℕ) * (Θ₂ : ℕ) := by
    have h := hlower.2.1
    omega
  have hC : C = (n : ℕ) ^ 2 := by
    have h := hlower.2.2
    omega
  have hones : ∀ u : AreaCell n, (areaCellBonds σ 2 u).ncard = 1 := by
    have hcard : (Finset.univ : Finset (AreaCell n)).card = (n : ℕ) ^ 2 := by
      simp [AreaCell, pow_two]
    have hsum : (∑ u : AreaCell n, (areaCellBonds σ 2 u).ncard) =
        (Finset.univ : Finset (AreaCell n)).card := by
      calc
        _ = (n : ℕ) ^ 2 := hC
        _ = (Finset.univ : Finset (AreaCell n)).card := hcard.symm
    have hone := ground_eq_one_of_sum_eq_card (s := Finset.univ)
      (f := fun u : AreaCell n => (areaCellBonds σ 2 u).ncard)
      (by intro u hu; exact ground_areaCellBonds_vertical_lower σ (hends 2) u)
      (by simpa using hsum)
    intro u
    exact hone u (Finset.mem_univ u)
  have hvertical : ∀ u : AreaCell n, Antitone
      (fiber 2 σ ((u.1.val : ℕ), (u.2.val : ℕ), 0)) := by
    intro u
    have hpos : areaCellBondPositions σ 2 u =
        fiberDisagreements (fiber 2 σ ((u.1.val : ℕ), (u.2.val : ℕ), 0)) := by
      ext z
      rfl
    have hcount := hones u
    rw [ground_areaCellBonds_ncard_eq_positions, hpos] at hcount
    exact ground_antitone_of_one_disagreement _
      (hends 2 ((u.1.val : ℕ), (u.2.val : ℕ), 0)) hcount
  have hverticalBase : ∀ u : AreaCell n, ∀ z : ℤ,
      σ (stepCube (areaCube u z) 2) ≤ σ (areaCube u z) := by
    intro u z
    have h := hvertical u (by omega : z ≤ z + 1)
    simpa [stepCube, setCubeCoord, cubeCoord, areaCube, fiber] using h
  have hverticalGlobal : AntitoneIn 2 σ :=
    ground_extend_baseDirection n Θ₁ Θ₂ M σ hσ 2 hverticalBase
  have hgraph : IsGraphConfiguration σ :=
    ground_graph_of_antitone_vertical σ (hends 2) hverticalGlobal
  let fX : AreaCell n → ℤ := fun u =>
    groundCharge σ ((u.1.val : ℕ), (u.2.val : ℕ)) -
      groundCharge σ ((u.1.val : ℕ) + 1, (u.2.val : ℕ))
  let fY : AreaCell n → ℤ := fun u =>
    groundCharge σ ((u.1.val : ℕ), (u.2.val : ℕ)) -
      groundCharge σ ((u.1.val : ℕ), (u.2.val : ℕ) + 1)
  have habsX : (∑ u : AreaCell n, Int.natAbs (fX u)) =
      (n : ℕ) * (Θ₁ : ℕ) := by
    have hupper : (∑ u : AreaCell n, Int.natAbs (fX u)) ≤ A := by
      calc
        _ ≤ ∑ u : AreaCell n, (areaCellBonds σ 0 u).ncard :=
          Finset.sum_le_sum (fun u _ => by
            dsimp [fX]
            exact ground_areaCellBonds_horizontal_lower σ (hends 2) u)
        _ = A := rfl
    have hlower := ground_absVariationX_all n Θ₁ Θ₂ M σ hσ
    simpa [fX] using Nat.le_antisymm (by simpa [hA] using hupper) hlower
  have habsY : (∑ u : AreaCell n, Int.natAbs (fY u)) =
      (n : ℕ) * (Θ₂ : ℕ) := by
    have hupper : (∑ u : AreaCell n, Int.natAbs (fY u)) ≤ B := by
      calc
        _ ≤ ∑ u : AreaCell n, (areaCellBonds σ 1 u).ncard :=
          Finset.sum_le_sum (fun u _ => by
            dsimp [fY]
            exact ground_areaCellBonds_horizontal_lower₂ σ (hends 2) u)
        _ = B := rfl
    have hlower := ground_absVariationY_all n Θ₁ Θ₂ M σ hσ
    simpa [fY] using Nat.le_antisymm (by simpa [hB] using hupper) hlower
  have hsumX : (∑ u : AreaCell n, (Int.natAbs (fX u) : ℤ)) =
      ∑ u : AreaCell n, fX u := by
    calc
      _ = ((∑ u : AreaCell n, Int.natAbs (fX u)) : ℤ) := by simp
      _ = (n : ℤ) * (Θ₁ : ℕ) := by exact_mod_cast habsX
      _ = ∑ u : AreaCell n, fX u := by
        rw [← ground_signedVariationX n Θ₁ Θ₂ M σ hσ]
  have hsumY : (∑ u : AreaCell n, (Int.natAbs (fY u) : ℤ)) =
      ∑ u : AreaCell n, fY u := by
    calc
      _ = ((∑ u : AreaCell n, Int.natAbs (fY u)) : ℤ) := by simp
      _ = (n : ℤ) * (Θ₂ : ℕ) := by exact_mod_cast habsY
      _ = ∑ u : AreaCell n, fY u := by
        rw [← ground_signedVariationY n Θ₁ Θ₂ M σ hσ]
  have hnonnegX : ∀ u : AreaCell n, 0 ≤ fX u := by
    have h := ground_nonneg_of_abs_sum_eq (s := Finset.univ) (f := fX) (by
      simpa using hsumX)
    intro u
    exact h u (Finset.mem_univ u)
  have hnonnegY : ∀ u : AreaCell n, 0 ≤ fY u := by
    have h := ground_nonneg_of_abs_sum_eq (s := Finset.univ) (f := fY) (by
      simpa using hsumY)
    intro u
    exact h u (Finset.mem_univ u)
  have hbase : ∀ u : AreaCell n, ∀ z : ℤ, ∀ i : Fin 3,
      σ (stepCube (areaCube u z) i) ≤ σ (areaCube u z) := by
    intro u z i
    fin_cases i
    · let x : ℤ := u.1.val
      let y : ℤ := u.2.val
      have hheight : TiltedIsing.columnHeight σ (x + 1, y) ≤
          TiltedIsing.columnHeight σ (x, y) := by
        have hq := hnonnegX u
        change 0 ≤ charge (fiber 2 σ (x, y, 0)) -
          charge (fiber 2 σ (x + 1, y, 0)) at hq
        rw [charge_column_eq_columnHeight σ (x, y),
          charge_column_eq_columnHeight σ (x + 1, y)] at hq
        exact sub_nonneg.mp hq
      change σ (x + 1, y, z) ≤ σ (x, y, z)
      rw [hgraph (x + 1, y) z, hgraph (x, y) z]
      by_cases hz : z < TiltedIsing.columnHeight σ (x + 1, y)
      · have hz' : z < TiltedIsing.columnHeight σ (x, y) := lt_of_lt_of_le hz hheight
        simp [hz, hz']
      · simp [hz]
    · let x : ℤ := u.1.val
      let y : ℤ := u.2.val
      have hheight : TiltedIsing.columnHeight σ (x, y + 1) ≤
          TiltedIsing.columnHeight σ (x, y) := by
        have hq := hnonnegY u
        change 0 ≤ charge (fiber 2 σ (x, y, 0)) -
          charge (fiber 2 σ (x, y + 1, 0)) at hq
        rw [charge_column_eq_columnHeight σ (x, y),
          charge_column_eq_columnHeight σ (x, y + 1)] at hq
        exact sub_nonneg.mp hq
      change σ (x, y + 1, z) ≤ σ (x, y, z)
      rw [hgraph (x, y + 1) z, hgraph (x, y) z]
      by_cases hz : z < TiltedIsing.columnHeight σ (x, y + 1)
      · have hz' : z < TiltedIsing.columnHeight σ (x, y) := lt_of_lt_of_le hz hheight
        simp [hz, hz']
      · simp [hz]
    · have h := hvertical u (by omega : z ≤ z + 1)
      simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, areaCube, fiber] using h
  exact ground_extend_baseAntitone n Θ₁ Θ₂ M σ hσ hbase

/-- Every torus configuration has nonnegative excess after sorting to the monotone surface
(Definition 2.3 [`def:image-law`]). -/
theorem imageLaw_excess_nonnegative (n Θ₁ Θ₂ : ℕ+)
    (I : IsingTorusConfig n Θ₁ Θ₂) : 0 ≤ excessEnergy n Θ₁ Θ₂ I := by
  let M := ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊
  rcases successive_images_periodic n Θ₁ Θ₂ M I.1 I.2 with
    ⟨⟨hτ, _⟩, ⟨hκ, _⟩, ⟨hφ, _⟩, _, _, hmono, hEτ, hEκ, hEφ⟩
  let φ : IsingTorusConfig n Θ₁ Θ₂ :=
    ⟨tetris 0 (tetris 1 (tetris 2 I.1)), hφ⟩
  have harea := imageLaw_sectorArea n Θ₁ Θ₂ φ hmono
  have henergy : TiltedIsing.isingEnergy n φ.1 ≤ TiltedIsing.isingEnergy n I.1 :=
    hEφ.trans (hEκ.trans hEτ)
  have hnat : sectorArea n Θ₁ Θ₂ ≤ TiltedIsing.isingEnergy n I.1 := by
    rw [← harea]
    exact henergy
  unfold excessEnergy
  exact sub_nonneg.mpr (by exact_mod_cast hnat)

/-- A monotone torus configuration has zero excess and is fixed by the sorting composition
(Definition 2.3 [`def:image-law`]). -/
theorem imageLaw_monotone_zeroExcess (n Θ₁ Θ₂ : ℕ+)
    (I : IsingTorusConfig n Θ₁ Θ₂) (hmono : IsMonotoneSurface I.1) :
    excessEnergy n Θ₁ Θ₂ I = 0 ∧ tetrisImage n Θ₁ Θ₂ I = I := by
  have harea := imageLaw_sectorArea n Θ₁ Θ₂ I hmono
  have hfixed := imageLaw_tetris_fixed_of_monotone n Θ₁ Θ₂ I hmono
  constructor
  · unfold excessEnergy
    rw [harea]
    simp
  · exact hfixed

/-- The image of the monotone ground state contributes unit weight to its sorting fiber, so
`Zβ(φ) ≥ 1` for every monotone image (Definition 2.3 [`def:image-law`]). -/
theorem imageLaw_monotone_fiberWeight_ge_one (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (φ : IsingTorusConfig n Θ₁ Θ₂) (hmono : IsMonotoneSurface φ.1) :
    1 ≤ imageFiberWeight β n Θ₁ Θ₂ φ := by
  classical
  letI : Fintype (IsingTorusConfig n Θ₁ Θ₂) := isingTorusConfig_fintype n Θ₁ Θ₂
  let F := {I : IsingTorusConfig n Θ₁ Θ₂ // tetrisImage n Θ₁ Θ₂ I = φ}
  letI : Fintype F := Fintype.ofFinite F
  have hfixed := imageLaw_tetris_fixed_of_monotone n Θ₁ Θ₂ φ hmono
  let p : F := ⟨φ, hfixed⟩
  have hzero := (imageLaw_monotone_zeroExcess n Θ₁ Θ₂ φ hmono).1
  have hterm : Real.exp (-β * excessEnergy n Θ₁ Θ₂ p.1) = 1 := by
    simp [p, hzero]
  unfold imageFiberWeight
  rw [tsum_fintype]
  calc
    1 = Real.exp (-β * excessEnergy n Θ₁ Θ₂ p.1) := hterm.symm
    _ ≤ ∑ I : F, Real.exp (-β * excessEnergy n Θ₁ Θ₂ I.1) :=
      Finset.single_le_sum
        (f := fun I : F => Real.exp (-β * excessEnergy n Θ₁ Θ₂ I.1))
        (fun I _ => (Real.exp_pos _).le) (Finset.mem_univ p)

/-- Every preimage in a torus sorting fiber has nonnegative excess; the zero-excess
configuration is precisely the monotone image itself, and its weight is normalized by the sector
reference energy (Definition 2.3 [`def:image-law`]). -/
theorem imageLaw_groundState (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (φ I : IsingTorusConfig n Θ₁ Θ₂)
    (hpre : tetrisImage n Θ₁ Θ₂ I = φ) :
    0 ≤ excessEnergy n Θ₁ Θ₂ I ∧
    (excessEnergy n Θ₁ Θ₂ I = 0 ↔ IsMonotoneSurface I.1) ∧
    (excessEnergy n Θ₁ Θ₂ I = 0 → I = φ) ∧
    Real.exp (-β * excessEnergy n Θ₁ Θ₂ I) =
      Real.exp (-β * (TiltedIsing.isingEnergy n I.1 : ℝ)) /
        Real.exp (-β * (sectorArea n Θ₁ Θ₂ : ℝ)) ∧
    1 ≤ imageFiberWeight β n Θ₁ Θ₂ φ := by
  refine ⟨imageLaw_excess_nonnegative n Θ₁ Θ₂ I, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hzero
      have hreal : (TiltedIsing.isingEnergy n I.1 : ℝ) =
          (sectorArea n Θ₁ Θ₂ : ℝ) := by
        have hsub : (TiltedIsing.isingEnergy n I.1 : ℝ) -
            (sectorArea n Θ₁ Θ₂ : ℝ) = 0 := by
          simpa [excessEnergy] using hzero
        linarith
      have hnat : TiltedIsing.isingEnergy n I.1 = sectorArea n Θ₁ Θ₂ := by
        exact_mod_cast hreal
      exact imageLaw_monotone_of_energy_eq n Θ₁ Θ₂ _ I.1 I.2 hnat
    · intro hmono
      exact (imageLaw_monotone_zeroExcess n Θ₁ Θ₂ I hmono).1
  · intro hzero
    have hmono := imageLaw_monotone_of_energy_eq n Θ₁ Θ₂ _ I.1 I.2 (by
      have hreal : (TiltedIsing.isingEnergy n I.1 : ℝ) =
          (sectorArea n Θ₁ Θ₂ : ℝ) := by
        have hsub : (TiltedIsing.isingEnergy n I.1 : ℝ) -
            (sectorArea n Θ₁ Θ₂ : ℝ) = 0 := by
          simpa [excessEnergy] using hzero
        linarith
      exact_mod_cast hreal)
    have hfixed := imageLaw_tetris_fixed_of_monotone n Θ₁ Θ₂ I hmono
    exact hfixed.symm.trans hpre
  · calc
      Real.exp (-β * excessEnergy n Θ₁ Θ₂ I) =
          Real.exp ((-β * (TiltedIsing.isingEnergy n I.1 : ℝ)) -
            (-β * (sectorArea n Θ₁ Θ₂ : ℝ))) := by
        congr 1
        unfold excessEnergy
        ring
      _ = Real.exp (-β * (TiltedIsing.isingEnergy n I.1 : ℝ)) /
          Real.exp (-β * (sectorArea n Θ₁ Θ₂ : ℝ)) := Real.exp_sub _ _
  · have hφmono : IsMonotoneSurface φ.1 := by
      let M := ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊
      rcases successive_images_periodic n Θ₁ Θ₂ M I.1 I.2 with
        ⟨_, _, _, _, _, hmono, _, _, _⟩
      have hval : (tetrisImage n Θ₁ Θ₂ I).1 = φ.1 := congrArg Subtype.val hpre
      rw [← hval]
      change IsMonotoneSurface (tetris 0 (tetris 1 (tetris 2 I.1)))
      exact hmono
    exact imageLaw_monotone_fiberWeight_ge_one β n Θ₁ Θ₂ φ hφmono

/-- The torus image law has a finite, positive partition sum and total mass one
(Definition 2.3 [`def:image-law`]). Finiteness follows from the frozen cutoff carrier being
finite; summing over the sorting fibers partitions that carrier. -/
theorem imageLaw_normalization (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Summable (fun φ : IsingTorusConfig n Θ₁ Θ₂ =>
      imageFiberWeight β n Θ₁ Θ₂ φ) ∧
    0 < (∑' φ : IsingTorusConfig n Θ₁ Θ₂,
      imageFiberWeight β n Θ₁ Θ₂ φ) ∧
    (∑' φ : IsingTorusConfig n Θ₁ Θ₂, imageLawMass β n Θ₁ Θ₂ φ) = 1 := by
  classical
  letI : Fintype (IsingTorusConfig n Θ₁ Θ₂) := isingTorusConfig_fintype n Θ₁ Θ₂
  let w : IsingTorusConfig n Θ₁ Θ₂ → ℝ := fun I =>
    Real.exp (-β * excessEnergy n Θ₁ Θ₂ I)
  have hpartition :
      (∑' φ : IsingTorusConfig n Θ₁ Θ₂, imageFiberWeight β n Θ₁ Θ₂ φ) =
        ∑' I : IsingTorusConfig n Θ₁ Θ₂, w I := by
    simp only [imageFiberWeight, w, tsum_fintype]
    exact Fintype.sum_fiberwise (tetrisImage n Θ₁ Θ₂)
      (fun I => Real.exp (-β * excessEnergy n Θ₁ Θ₂ I))
  have hsum : Summable (fun φ : IsingTorusConfig n Θ₁ Θ₂ =>
      imageFiberWeight β n Θ₁ Θ₂ φ) := by
    exact (hasSum_fintype _).summable
  have hdenom : 0 < (∑' φ : IsingTorusConfig n Θ₁ Θ₂,
      imageFiberWeight β n Θ₁ Θ₂ φ) := by
    rw [hpartition, tsum_fintype]
    obtain ⟨I⟩ := isingTorusConfig_nonempty n Θ₁ Θ₂
    have hterm : 0 < w I := Real.exp_pos _
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun J _ => by dsimp [w]; positivity) (Finset.mem_univ I))
  have hdenomW : 0 < (∑' I : IsingTorusConfig n Θ₁ Θ₂, w I) := by
    rw [← hpartition]
    exact hdenom
  have hmass :
      (∑' φ : IsingTorusConfig n Θ₁ Θ₂, imageLawMass β n Θ₁ Θ₂ φ) = 1 := by
    rw [tsum_fintype]
    unfold imageLawMass
    calc
      (∑ φ : IsingTorusConfig n Θ₁ Θ₂,
          imageFiberWeight β n Θ₁ Θ₂ φ /
            (∑' ψ : IsingTorusConfig n Θ₁ Θ₂,
              imageFiberWeight β n Θ₁ Θ₂ ψ)) =
          (∑ φ : IsingTorusConfig n Θ₁ Θ₂,
            imageFiberWeight β n Θ₁ Θ₂ φ) /
            (∑' ψ : IsingTorusConfig n Θ₁ Θ₂,
              imageFiberWeight β n Θ₁ Θ₂ ψ) := by
            rw [Finset.sum_div]
      _ = 1 := by
        have hnum :
            (∑ φ : IsingTorusConfig n Θ₁ Θ₂,
              imageFiberWeight β n Θ₁ Θ₂ φ) =
              ∑' φ : IsingTorusConfig n Θ₁ Θ₂,
                imageFiberWeight β n Θ₁ Θ₂ φ :=
          (tsum_fintype (f := fun φ : IsingTorusConfig n Θ₁ Θ₂ =>
            imageFiberWeight β n Θ₁ Θ₂ φ)).symm
        rw [hnum, hpartition]
        exact div_self (ne_of_gt hdenomW)
  exact ⟨hsum, hdenom, hmass⟩

/-- The area of every monotone surface with the prescribed tilted windings is
`N₀ = n (n + Θ₁ + Θ₂)` (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem isingMultipleSurfaces_monotoneArea (n Θ₁ Θ₂ : ℕ+)
    (σ : IsingTorusConfig n Θ₁ Θ₂) (hmono : IsMonotoneSurface σ.1) :
    TiltedIsing.isingEnergy n σ.1 =
      (n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) := by
  rw [imageLaw_sectorArea n Θ₁ Θ₂ σ hmono]
  simp [sectorArea]
  ring

/-- The physical tilted period lattice has no nonzero vector parallel to the vertical
coordinate axis (the proof of Proposition 3.23 [`prop:interface-first-fiber`]). -/
theorem interfaceFirstFiber_noVerticalPeriod (n Θ₁ Θ₂ : ℕ+) :
    ∀ γ : ℤ × ℤ × ℤ, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ →
      γ.1 = 0 → γ.2.1 = 0 → γ.2.2 = 0 := by
  intro γ hγ hx hy
  rcases hγ with ⟨a, b, rfl⟩
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt n.pos)
  have ha : a = 0 := (mul_eq_zero.mp (by simpa using hx)).resolve_right hn
  have hb : b = 0 := (mul_eq_zero.mp (by simpa using hy)).resolve_right hn
  simp [ha, hb]

end TiltedIsing.Impl.Tetris

end
