-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.FiberPartition
public import TiltedIsing.Impl.Tetris.StepExcess
public import Mathlib.Order.Filter.AtTopBot.Basic

import TiltedIsing.Impl.Models.Basic

@[expose] public section

namespace TiltedIsing.Impl.Sos

open Filter TiltedIsing.Impl.Tetris

private theorem graphOfVerticalAntitone (σ : Cube → Bool)
    (hends : HasFiberEnds 2 σ) (hmono : AntitoneIn 2 σ) : IsGraphConfiguration σ := by
  intro x z
  let ω := fiber 2 σ (x.1, x.2, 0)
  have hω : HasEnds ω := hends (x.1, x.2, 0)
  have hωanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hk := hmono (x.1, x.2, k)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
  have heq := sorted_unique ω hω ω hω hωanti rfl
  have hcol : charge ω = TiltedIsing.columnHeight σ x := by
    simpa [ω] using charge_column_eq_columnHeight σ x
  have hv := congrFun heq z
  simpa [ω, fiber, setCubeCoord, sorted, hcol] using hv

private theorem graphOfSosInput (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (S : Cube → Bool) (hS : S ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hmono : IsSosInputSurface S) : IsGraphConfiguration S := by
  exact graphOfVerticalAntitone S
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M S hS 2) hmono

private theorem tetrisEqSelfOfAntitone (i : Fin 3) (σ : Cube → Bool)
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

private theorem tetrisOneOfSos_isHMSOS (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (S : Cube → Bool) (hS : S ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hmono : IsSosInputSurface S) : IsHMSOSSurface (tetris 1 S) := by
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M S hS
  have hfix : tetris 2 S = S :=
    tetrisEqSelfOfAntitone 2 S (hends 2) hmono
  have hsorted := successive_images_periodic n Θ₁ Θ₂ M S hS
  simpa [hfix] using hsorted.2.2.2.2.1

private noncomputable def slabPlaneOffset (n Θ₁ Θ₂ : ℕ+) (x : Square) : ℝ :=
  ((((Θ₁ : ℕ) : ℝ) * ((x.1 : ℝ) + 1 / 2) +
    ((Θ₂ : ℕ) : ℝ) * ((x.2 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))

/-- The charge height of a direction-0 sorting fiber of the monotone reference. Its transverse
coordinates are `(x₂,x₃)` (eq. (2.10) [`eq:fiber-truncation`], after relabeling coordinates). -/
noncomputable def t1SortingFiberHeight (φ : Cube → Bool) (v : Square) : ℤ :=
  charge (fiber 0 φ (0, v.1, v.2))

/-- Direction-0 fibers of an outer inverse-step candidate, indexed by their sorting plane. -/
def t1SortingFibers (H : Cube → Bool) : Square → ℤ → Bool :=
  fun v k => fiber 0 H (0, v.1, v.2) k

/-- The outer inverse T₁ cutoff, measured on `x₁` sorting fibers from the immediate image `φ`.
This is the `k` coordinate in `eq:fiber-truncation` after relabeling (eq. (2.10) [`eq:fiber-truncation`]; §3.2.2 [`sec:sos-exact-fiber`]). -/
def T1FiberTruncation (φ H : Cube → Bool) (J : ℕ) : Prop :=
  FiberTruncation (t1SortingFiberHeight φ) J (t1SortingFibers H)

/-- A cutoff large enough to contain every finite-volume two-step history in the fixed tilted
carrier. -/
def sosHistoryFiberCutoff (n : ℕ+) (M : ℕ) : ℕ := 2 * (n : ℕ) * M + 5

private def sortingFiberBase (i : Fin 3) (v : Square) : Cube :=
  match i.val with
  | 0 => (0, v.1, v.2)
  | 1 => (v.1, 0, v.2)
  | _ => (v.1, v.2, 0)

private noncomputable def sortingFiberSlope (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) : ℝ :=
  ![(((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ)),
    (((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)), 1] i

private noncomputable def sortingFiberOffset (n Θ₁ Θ₂ : ℕ+)
    (i : Fin 3) (c : Cube) : ℝ :=
  TiltedIsing.Impl.Tetris.tiltedHeight n Θ₁ Θ₂ (setCubeCoord c i 0)

private theorem sortingFiberSlope_pos (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    0 < sortingFiberSlope n Θ₁ Θ₂ i := by
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by positivity
  have h₁ : (0 : ℝ) < ((Θ₁ : ℕ) : ℝ) := by positivity
  have h₂ : (0 : ℝ) < ((Θ₂ : ℕ) : ℝ) := by positivity
  fin_cases i <;> simp [sortingFiberSlope, hn, h₁, h₂]

private theorem tiltedHeight_along_fiber (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (c : Cube) (k : ℤ) :
    TiltedIsing.Impl.Tetris.tiltedHeight n Θ₁ Θ₂ (setCubeCoord c i k) =
      sortingFiberSlope n Θ₁ Θ₂ i * (k : ℝ) + sortingFiberOffset n Θ₁ Θ₂ i c := by
  fin_cases i <;>
    simp [sortingFiberSlope, sortingFiberOffset,
      TiltedIsing.Impl.Tetris.tiltedHeight, setCubeCoord] <;> ring_nf

private theorem sortingFiber_slabBounds (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (i : Fin 3) (c : Cube) :
    (∀ k : ℤ, (k : ℝ) < (-(M : ℝ) - sortingFiberOffset n Θ₁ Θ₂ i c) /
        sortingFiberSlope n Θ₁ Θ₂ i → fiber i σ c k = true) ∧
    (∀ k : ℤ, ((M : ℝ) - sortingFiberOffset n Θ₁ Θ₂ i c) /
        sortingFiberSlope n Θ₁ Θ₂ i < (k : ℝ) → fiber i σ c k = false) := by
  have hs := sortingFiberSlope_pos n Θ₁ Θ₂ i
  constructor
  · intro k hk
    apply hσ.2.1 (setCubeCoord c i k)
    have ht := (lt_div_iff₀ hs).mp hk
    have hh := tiltedHeight_along_fiber n Θ₁ Θ₂ i c k
    unfold TiltedIsing.InBottomSlab
    unfold TiltedIsing.Impl.Tetris.tiltedHeight at hh
    unfold TiltedIsing.Impl.Tetris.tiltedHeight at *
    nlinarith
  · intro k hk
    apply hσ.2.2 (setCubeCoord c i k)
    have ht := (div_lt_iff₀ hs).mp hk
    have hh := tiltedHeight_along_fiber n Θ₁ Θ₂ i c k
    unfold TiltedIsing.InTopSlab
    unfold TiltedIsing.Impl.Tetris.tiltedHeight at hh
    unfold TiltedIsing.Impl.Tetris.tiltedHeight at *
    nlinarith

private theorem tetrisFiber_isChargeGraph (i : Fin 3) (σ : Cube → Bool)
    (hends : HasFiberEnds i σ) (v : Square) (k : ℤ) :
    fiber i (tetris i σ) (sortingFiberBase i v) k =
      decide (k < charge (fiber i (tetris i σ) (sortingFiberBase i v))) := by
  let c := sortingFiberBase i v
  have hsorted := tetris_fiber_sorted i σ hends c
  have hcharge := charge_sorted (fiber i σ c) (hends c)
  rw [hsorted, sorted, hcharge]

/-- A graph surface in the tilted slab has a column height between the two slab cuts. -/
private theorem columnHeight_slabBounds (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (x : Square) :
    Int.floor (-(M : ℝ) - slabPlaneOffset n Θ₁ Θ₂ x - 1 / 2) ≤
        TiltedIsing.columnHeight σ x ∧
      TiltedIsing.columnHeight σ x ≤ Int.ceil ((M : ℝ) - slabPlaneOffset n Θ₁ Θ₂ x) := by
  let t : ℝ := ((((Θ₁ : ℕ) : ℝ) * ((x.1 : ℝ) + 1 / 2) +
    ((Θ₂ : ℕ) : ℝ) * ((x.2 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))
  let lo : ℝ := -(M : ℝ) - t - 1 / 2
  let hi : ℝ := (M : ℝ) - t
  let zlo : ℤ := Int.floor lo - 1
  let zhi : ℤ := Int.ceil hi
  have hzlo : (zlo : ℝ) < lo := by
    dsimp [zlo]
    have hfloor := Int.floor_le lo
    push_cast
    linarith
  have hbottom : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (x.1, x.2, zlo) := by
    unfold TiltedIsing.InBottomSlab
    dsimp [lo, t] at hzlo ⊢
    linarith
  have hspinlo : σ (x.1, x.2, zlo) = true := hσ.2.1 _ hbottom
  have hcutlo : zlo < TiltedIsing.columnHeight σ x := by
    have hgraphlo := hgraph x zlo
    have hdec : decide (zlo < TiltedIsing.columnHeight σ x) = true :=
      hgraphlo.symm.trans hspinlo
    exact of_decide_eq_true hdec
  have hlo : Int.floor lo ≤ TiltedIsing.columnHeight σ x := by
    dsimp [zlo] at hcutlo
    omega
  have hhi : (hi : ℝ) ≤ zhi := by
    dsimp [zhi, hi]
    exact Int.le_ceil _
  have htop : TiltedIsing.InTopSlab n Θ₁ Θ₂ M (x.1, x.2, zhi) := by
    unfold TiltedIsing.InTopSlab
    dsimp [zhi, hi, t] at hhi ⊢
    linarith
  have hspinhi : σ (x.1, x.2, zhi) = false := hσ.2.2 _ htop
  have hcutHi : TiltedIsing.columnHeight σ x ≤ zhi := by
    have hgraphhi := hgraph x zhi
    have hdec : decide (zhi < TiltedIsing.columnHeight σ x) = false :=
      hgraphhi.symm.trans hspinhi
    exact le_of_not_gt (of_decide_eq_false hdec)
  exact ⟨hlo, hcutHi⟩

private theorem columnHeight_difference_bound (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ τ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hτ : τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraphσ : IsGraphConfiguration σ) (hgraphτ : IsGraphConfiguration τ)
    (x : Square) :
    Int.natAbs (TiltedIsing.columnHeight σ x - TiltedIsing.columnHeight τ x) ≤
      2 * M + 3 := by
  let t : ℝ := ((((Θ₁ : ℕ) : ℝ) * ((x.1 : ℝ) + 1 / 2) +
    ((Θ₂ : ℕ) : ℝ) * ((x.2 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))
  let lo : ℤ := Int.floor (-(M : ℝ) - t - 1 / 2)
  let hi : ℤ := Int.ceil ((M : ℝ) - t)
  have hσrange := columnHeight_slabBounds n Θ₁ Θ₂ M σ hσ hgraphσ x
  have hτrange := columnHeight_slabBounds n Θ₁ Θ₂ M τ hτ hgraphτ x
  have hloσ : lo ≤ TiltedIsing.columnHeight σ x := by
    simpa [lo, t, slabPlaneOffset] using hσrange.1
  have hloτ : lo ≤ TiltedIsing.columnHeight τ x := by
    simpa [lo, t, slabPlaneOffset] using hτrange.1
  have hhiσ : TiltedIsing.columnHeight σ x ≤ hi := by
    simpa [hi, t, slabPlaneOffset] using hσrange.2
  have hhiτ : TiltedIsing.columnHeight τ x ≤ hi := by
    simpa [hi, t, slabPlaneOffset] using hτrange.2
  have hhiReal : (hi : ℝ) < (M : ℝ) - t + 1 := by
    dsimp [hi]
    exact Int.ceil_lt_add_one _
  have hloReal : -(M : ℝ) - t - 1 / 2 < (lo : ℝ) + 1 := by
    dsimp [lo]
    exact Int.lt_floor_add_one _
  have hwidthR : ((hi - lo : ℤ) : ℝ) ≤ 2 * (M : ℝ) + 3 := by
    dsimp [hi, lo] at hhiReal hloReal ⊢
    push_cast at hhiReal hloReal ⊢
    nlinarith
  have hwidth : hi - lo ≤ (2 * M + 3 : ℕ) := by
    exact_mod_cast hwidthR
  have hdiff₁ : TiltedIsing.columnHeight σ x - TiltedIsing.columnHeight τ x ≤ hi - lo := by
    omega
  have hdiff₂ : TiltedIsing.columnHeight τ x - TiltedIsing.columnHeight σ x ≤ hi - lo := by
    omega
  by_cases hsign : 0 ≤ TiltedIsing.columnHeight σ x - TiltedIsing.columnHeight τ x
  · have hcast : ((Int.natAbs (TiltedIsing.columnHeight σ x -
        TiltedIsing.columnHeight τ x) : ℕ) : ℤ) ≤ (2 * M + 3 : ℤ) := by
      rw [Int.natAbs_of_nonneg hsign]
      exact_mod_cast hdiff₁.trans hwidth
    exact_mod_cast hcast
  · have hsign' : 0 ≤ TiltedIsing.columnHeight τ x - TiltedIsing.columnHeight σ x := by omega
    have hcast : ((Int.natAbs (TiltedIsing.columnHeight σ x -
        TiltedIsing.columnHeight τ x) : ℕ) : ℤ) ≤ (2 * M + 3 : ℤ) := by
      rw [show TiltedIsing.columnHeight σ x - TiltedIsing.columnHeight τ x =
        -(TiltedIsing.columnHeight τ x - TiltedIsing.columnHeight σ x) by omega,
        Int.natAbs_neg, Int.natAbs_of_nonneg hsign']
      exact_mod_cast hdiff₂.trans hwidth
    exact_mod_cast hcast

private theorem intSubBounds_of_natAbs_le (a b : ℤ) (J : ℕ)
    (h : Int.natAbs (a - b) ≤ J) : a - b ≤ (J : ℤ) ∧ b - a ≤ (J : ℤ) := by
  have hcast : ((Int.natAbs (a - b) : ℕ) : ℤ) ≤ (J : ℤ) := by exact_mod_cast h
  constructor
  · by_cases hab : 0 ≤ a - b
    · simpa [Int.natAbs_of_nonneg hab] using hcast
    · omega
  · by_cases hab : 0 ≤ a - b
    · omega
    · have hba : 0 ≤ b - a := by omega
      have habs : ((Int.natAbs (a - b) : ℕ) : ℤ) = b - a := by
        rw [show a - b = -(b - a) by omega, Int.natAbs_neg,
          Int.natAbs_of_nonneg hba]
      simpa [habs] using hcast

private theorem fiberTruncation_of_columnHeight_bound (J : ℕ)
    (φ H : Cube → Bool) (hgraphH : IsGraphConfiguration H)
    (hbound : ∀ x, Int.natAbs
      (TiltedIsing.columnHeight H x - TiltedIsing.columnHeight φ x) ≤ J) :
    FiberTruncation (fun x => TiltedIsing.columnHeight φ x) J (fun x => column H x) := by
  intro x k hk
  have hbounds := intSubBounds_of_natAbs_le
    (TiltedIsing.columnHeight H x) (TiltedIsing.columnHeight φ x) J (hbound x)
  by_cases hkφ : k < TiltedIsing.columnHeight φ x
  · have hnat : ((Int.natAbs (k - TiltedIsing.columnHeight φ x) : ℕ) : ℤ) =
        TiltedIsing.columnHeight φ x - k := by
      rw [show k - TiltedIsing.columnHeight φ x =
        -(TiltedIsing.columnHeight φ x - k) by omega, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)]
    have hkNat : (J : ℤ) < ((Int.natAbs
        (k - TiltedIsing.columnHeight φ x) : ℕ) : ℤ) := by exact_mod_cast hk
    rw [hnat] at hkNat
    have hkJ : (J : ℤ) < TiltedIsing.columnHeight φ x - k := by
      exact hkNat
    have hkH : k < TiltedIsing.columnHeight H x := by omega
    simp [column, fiber, setCubeCoord, hgraphH x k, hkH, hkφ]
  · have hφk : TiltedIsing.columnHeight φ x ≤ k := le_of_not_gt hkφ
    have hnat : ((Int.natAbs (k - TiltedIsing.columnHeight φ x) : ℕ) : ℤ) =
        k - TiltedIsing.columnHeight φ x := by
      rw [Int.natAbs_of_nonneg (by omega)]
    have hkNat : (J : ℤ) < ((Int.natAbs
        (k - TiltedIsing.columnHeight φ x) : ℕ) : ℤ) := by exact_mod_cast hk
    rw [hnat] at hkNat
    have hkJ : (J : ℤ) < k - TiltedIsing.columnHeight φ x := by
      exact hkNat
    have hkH : TiltedIsing.columnHeight H x ≤ k := by omega
    simp [column, fiber, setCubeCoord, hgraphH x k,
      not_lt.mpr hkH, not_lt.mpr hφk]

/-- The finite outer inverse fiber above a monotone surface on the tilted carrier. -/
abbrev HmsosOuterFiber (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool) :=
  {H : HmsosTorusSurface n Θ₁ Θ₂ M // tetris 0 H.1 = φ}

/-- The inverse-step restrictions at distance `J`, measured from the immediate references.
The first factor restricts the HMSOS intermediate relative to `φ`; the second restricts the SOS
surface relative to that intermediate (§3.2.2 [`sec:sos-exact-fiber`]). -/
def TwoStepFiberTruncation (n Θ₁ Θ₂ : ℕ+) (M J : ℕ)
    (φ H S : Cube → Bool) : Prop :=
  T1FiberTruncation φ H J ∧ T2FiberTruncation H S J

/-- The finite truncated full SOS fiber, with both inverse-step cutoffs relative to their
immediate references (§3.2.2 [`sec:sos-exact-fiber`]). -/
def SosHistoryTruncatedFiber (n Θ₁ Θ₂ : ℕ+) (M J : ℕ) (φ : Cube → Bool) :=
  {S : SosTorusSurface n Θ₁ Θ₂ M //
    tetris 0 (tetris 1 S.1) = φ ∧
      TwoStepFiberTruncation n Θ₁ Θ₂ M J φ (tetris 1 S.1) S.1}

/-- Histories in the two-stage finite periodic carrier without either cutoff. -/
def SosHistoryFiber (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool) :=
  {S : SosTorusSurface n Θ₁ Θ₂ M // tetris 0 (tetris 1 S.1) = φ}

private theorem fiberTruncation_mono {h : Square → ℤ} {ω : Square → ℤ → Bool}
    {J K : ℕ} (hJK : J ≤ K) (hJ : FiberTruncation h J ω) :
    FiberTruncation h K ω := by
  intro x k hk
  exact hJ x k (lt_of_le_of_lt hJK hk)

private theorem fiberTruncation_of_slabTails (J : ℕ) (lo hi : ℝ)
    (h : ℤ) (ω reference : ℤ → Bool)
    (hreference : ∀ k, reference k = decide (k < h))
    (hlo : Int.floor lo ≤ h) (hhi : h ≤ Int.ceil hi + 1)
    (hwidth : hi - lo + 2 ≤ (J : ℝ))
    (hωlo : ∀ k : ℤ, (k : ℝ) < lo → ω k = true)
    (hωhi : ∀ k : ℤ, hi < (k : ℝ) → ω k = false) :
    ∀ k, J < (k - h).natAbs → ω k = reference k := by
  intro k hk
  by_cases hkh : k < h
  · have hkCast : (J : ℤ) < ((k - h).natAbs : ℤ) := by exact_mod_cast hk
    have hnat : (k - h).natAbs = h - k := by
      rw [show k - h = -(h - k) by omega, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)]
    rw [hnat] at hkCast
    have hkInt : k + (J : ℤ) < h := by omega
    have hkR' : (k : ℝ) + (J : ℝ) < (h : ℝ) := by exact_mod_cast hkInt
    have hkR : (k : ℝ) < (h : ℝ) - (J : ℝ) := by linarith
    have hceil : (Int.ceil hi : ℝ) < hi + 1 := Int.ceil_lt_add_one hi
    have hhR : (h : ℝ) < hi + 2 := by
      have hcast : (h : ℝ) ≤ (Int.ceil hi : ℝ) + 1 := by exact_mod_cast hhi
      linarith
    have hklo : (k : ℝ) < lo := by linarith
    have hω := hωlo k hklo
    rw [hω, hreference k]
    simp [hkh]
  · have hkh' : h ≤ k := le_of_not_gt hkh
    have hkCast : (J : ℤ) < ((k - h).natAbs : ℤ) := by exact_mod_cast hk
    rw [Int.natAbs_of_nonneg (by omega : 0 ≤ k - h)] at hkCast
    have hkr : (J : ℝ) < (k : ℝ) - (h : ℝ) := by exact_mod_cast hkCast
    have hfloor : lo < (Int.floor lo : ℝ) + 1 := Int.lt_floor_add_one lo
    have hloR : lo - 1 < (h : ℝ) := by
      have hcast : (Int.floor lo : ℝ) ≤ (h : ℝ) := by exact_mod_cast hlo
      linarith
    have hkhi : hi < (k : ℝ) := by linarith
    have hω := hωhi k hkhi
    rw [hω, hreference k]
    simp [hkh]

private theorem sortingFiberTruncation_of_tiltedConfigs
    (n Θ₁ Θ₂ : ℕ+) (M J : ℕ) (i : Fin 3)
    (hi : i = 0 ∨ i = 1)
    (hJ : sosHistoryFiberCutoff n M ≤ J)
    (reference candidate : Cube → Bool)
    (hreferenceCarrier : reference ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hcandidateCarrier : candidate ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hreferenceStep : ∀ v k,
      fiber i reference (sortingFiberBase i v) k =
        decide (k < charge (fiber i reference (sortingFiberBase i v)))) :
    FiberTruncation (fun v => charge (fiber i reference (sortingFiberBase i v))) J
      (fun v k => fiber i candidate (sortingFiberBase i v) k) := by
  intro v k hk
  let c := sortingFiberBase i v
  let lo := (-(M : ℝ) - sortingFiberOffset n Θ₁ Θ₂ i c) /
    sortingFiberSlope n Θ₁ Θ₂ i
  let hi' := ((M : ℝ) - sortingFiberOffset n Θ₁ Θ₂ i c) /
    sortingFiberSlope n Θ₁ Θ₂ i
  have htailsRef := sortingFiber_slabBounds n Θ₁ Θ₂ M reference hreferenceCarrier i c
  have htailsCand := sortingFiber_slabBounds n Θ₁ Θ₂ M candidate hcandidateCarrier i c
  have hslope := sortingFiberSlope_pos n Θ₁ Θ₂ i
  have hwidthEq : hi' - lo = (2 * (M : ℝ)) / sortingFiberSlope n Θ₁ Θ₂ i := by
    dsimp [hi', lo]
    field_simp
    ring
  have hratio : (2 * (M : ℝ)) / sortingFiberSlope n Θ₁ Θ₂ i ≤
      2 * ((n : ℕ) : ℝ) * (M : ℝ) := by
    rcases hi with hi | hi
    · subst i
      have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by positivity
      have hratioEq : (2 * (M : ℝ)) / (((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ)) =
          (2 * ((n : ℕ) : ℝ) * (M : ℝ)) / ((Θ₁ : ℕ) : ℝ) := by
        field_simp [ne_of_gt hn,
          ne_of_gt (show (0 : ℝ) < ((Θ₁ : ℕ) : ℝ) by positivity)] <;> ring
      have hslope : sortingFiberSlope n Θ₁ Θ₂ 0 =
          ((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ) := by simp [sortingFiberSlope]
      rw [hslope, hratioEq]
      have hθR : (0 : ℝ) < ((Θ₁ : ℕ) : ℝ) := by positivity
      have hθnat0 : 0 < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.2
      have hθnat : 1 ≤ (Θ₁ : ℕ) := by omega
      have hθ : (1 : ℝ) ≤ ((Θ₁ : ℕ) : ℝ) := by exact_mod_cast hθnat
      have hM : (0 : ℝ) ≤ (M : ℝ) := by positivity
      have hbase : (0 : ℝ) ≤ 2 * ((n : ℕ) : ℝ) * (M : ℝ) := by positivity
      apply (div_le_iff₀ hθR).2
      calc
        2 * ((n : ℕ) : ℝ) * (M : ℝ) =
            (2 * ((n : ℕ) : ℝ) * (M : ℝ)) * 1 := by ring
        _ ≤ (2 * ((n : ℕ) : ℝ) * (M : ℝ)) * ((Θ₁ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hθ hbase
    · subst i
      have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by positivity
      have hratioEq : (2 * (M : ℝ)) / (((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)) =
          (2 * ((n : ℕ) : ℝ) * (M : ℝ)) / ((Θ₂ : ℕ) : ℝ) := by
        field_simp [ne_of_gt hn,
          ne_of_gt (show (0 : ℝ) < ((Θ₂ : ℕ) : ℝ) by positivity)] <;> ring
      have hslope : sortingFiberSlope n Θ₁ Θ₂ 1 =
          ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ) := by simp [sortingFiberSlope]
      rw [hslope, hratioEq]
      have hθR : (0 : ℝ) < ((Θ₂ : ℕ) : ℝ) := by positivity
      have hθnat0 : 0 < (Θ₂ : ℕ) := by exact_mod_cast Θ₂.2
      have hθnat : 1 ≤ (Θ₂ : ℕ) := by omega
      have hθ : (1 : ℝ) ≤ ((Θ₂ : ℕ) : ℝ) := by exact_mod_cast hθnat
      have hM : (0 : ℝ) ≤ (M : ℝ) := by positivity
      have hbase : (0 : ℝ) ≤ 2 * ((n : ℕ) : ℝ) * (M : ℝ) := by positivity
      apply (div_le_iff₀ hθR).2
      calc
        2 * ((n : ℕ) : ℝ) * (M : ℝ) =
            (2 * ((n : ℕ) : ℝ) * (M : ℝ)) * 1 := by ring
        _ ≤ (2 * ((n : ℕ) : ℝ) * (M : ℝ)) * ((Θ₂ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hθ hbase
  have hJreal : 2 * ((n : ℕ) : ℝ) * (M : ℝ) + 5 ≤ (J : ℝ) := by
    have hJ' : (sosHistoryFiberCutoff n M : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    norm_num [sosHistoryFiberCutoff] at hJ' ⊢
    exact hJ'
  have hmargin : hi' - lo + 2 ≤ (J : ℝ) := by rw [hwidthEq]; linarith
  let h := charge (fiber i reference c)
  have hstep : ∀ z, fiber i reference c z = decide (z < h) := by
    intro z
    simpa [h, c] using hreferenceStep v z
  have hlo : Int.floor lo ≤ h := by
    have hklo : ((Int.floor lo - 1 : ℤ) : ℝ) < lo := by
      have hfloor := Int.floor_le lo
      push_cast
      linarith
    have htrue := htailsRef.1 (Int.floor lo - 1) (by simpa [lo] using hklo)
    have hlt : Int.floor lo - 1 < h := of_decide_eq_true (by simpa [hstep] using htrue)
    omega
  have hhi : h ≤ Int.ceil hi' + 1 := by
    have htop : hi' < ((Int.ceil hi' + 1 : ℤ) : ℝ) := by
      have hceil := Int.le_ceil hi'
      push_cast
      linarith
    have hfalse := htailsRef.2 (Int.ceil hi' + 1) (by simpa [hi'] using htop)
    have hnot : ¬ Int.ceil hi' + 1 < h := of_decide_eq_false (by simpa [hstep] using hfalse)
    omega
  have hcut := fiberTruncation_of_slabTails J lo hi' h
    (fiber i candidate c) (fiber i reference c) hstep hlo hhi hmargin
    (by intro z hz; exact htailsCand.1 z (by simpa [lo] using hz))
    (by intro z hz; exact htailsCand.2 z (by simpa [hi'] using hz))
  calc
    fiber i candidate c k = fiber i reference c k := hcut k hk
    _ = decide (k < charge (fiber i reference c)) := hreferenceStep v k

/-- Both inverse steps of every finite-volume history satisfy the sorting-direction cutoffs once
the cutoff exceeds the slab width on either horizontal sorting axis
(§3.2.2 [`sec:sos-exact-fiber`]; eq. (2.10) [`eq:fiber-truncation`]). -/
private theorem sosHistoryFiber_cutoff_bound (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : Cube → Bool) (hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hφmono : IsMonotoneSurface φ) (S : SosHistoryFiber n Θ₁ Θ₂ M φ) :
    TwoStepFiberTruncation n Θ₁ Θ₂ M (sosHistoryFiberCutoff n M)
      φ (tetris 1 S.1.1) S.1.1 := by
  let H := tetris 1 S.1.1
  have hHCarrier : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ M S.1.1 S.1.2.1 1
  have hT0 : tetris 0 H = φ := by simpa [H] using S.2
  have houterStep : ∀ v k,
      t1SortingFibers φ v k = decide (k < t1SortingFiberHeight φ v) := by
    intro v k
    have h := tetrisFiber_isChargeGraph 0 H
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M H hHCarrier 0) v k
    rw [hT0] at h
    simpa [t1SortingFibers, t1SortingFiberHeight, sortingFiberBase] using h
  have hinnerStep : ∀ v k,
      t2SortingFibers H v k = decide (k < t2SortingFiberHeight H v) := by
    intro v k
    have h := tetrisFiber_isChargeGraph 1 S.1.1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M S.1.1 S.1.2.1 1) v k
    rw [show tetris 1 S.1.1 = H by rfl] at h
    change fiber 1 H (v.1, 0, v.2) k =
      decide (k < charge (fiber 1 H (v.1, 0, v.2)))
    exact h
  have houter := sortingFiberTruncation_of_tiltedConfigs n Θ₁ Θ₂ M
    (sosHistoryFiberCutoff n M) 0 (Or.inl rfl) le_rfl φ H hφCarrier hHCarrier houterStep
  have hinner := sortingFiberTruncation_of_tiltedConfigs n Θ₁ Θ₂ M
    (sosHistoryFiberCutoff n M) 1 (Or.inr rfl) le_rfl H S.1.1 hHCarrier S.1.2.1 hinnerStep
  have houter' : T1FiberTruncation φ H (sosHistoryFiberCutoff n M) := by
    change FiberTruncation (fun v => charge (fiber 0 φ (0, v.1, v.2)))
      (sosHistoryFiberCutoff n M) (fun v k => fiber 0 H (0, v.1, v.2) k)
    exact houter
  have hinner' : T2FiberTruncation H S.1.1 (sosHistoryFiberCutoff n M) := by
    change FiberTruncation (fun v => charge (fiber 1 H (v.1, 0, v.2)))
      (sosHistoryFiberCutoff n M) (fun v k => fiber 1 S.1.1 (v.1, 0, v.2) k)
    exact hinner
  exact ⟨houter', hinner'⟩

/-- The finite truncated HMSOS inverse fiber in the outer step, with the cutoff on the `x₁`
sorting fibers relative to the monotone image. -/
def HmsosOuterTruncatedFiber (n Θ₁ Θ₂ : ℕ+) (M J : ℕ) (φ : Cube → Bool) :=
  {H : HmsosOuterFiber n Θ₁ Θ₂ M φ //
    T1FiberTruncation φ H.1.1 J}

/-- The inner truncated fiber is the `T₂` sorting-fiber carrier from
`FiberPartition.lean`; its partition sum is `sosHmsosFiberPartitionFunction`. -/
abbrev SosInnerTruncatedFiber (n Θ₁ Θ₂ : ℕ+) (M J : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :=
  SosHmsosTruncatedFiber n Θ₁ Θ₂ M J H

/-- The unrestricted finite-volume SOS inverse fiber above a fixed HMSOS intermediate. -/
def SosInnerFiber (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :=
  {S : SosTorusSurface n Θ₁ Θ₂ M // tetris 1 S.1 = H.1}

/-- Unnormalized truncated SOS fiber partition function on the frozen finite tilted carrier. -/
noncomputable def sosHistoryTruncatedPartitionFunction (n Θ₁ Θ₂ : ℕ+)
    (M J : ℕ) (φ : Cube → Bool) (β : ℝ) : ℝ :=
  ∑' S : SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ,
    Real.exp (-β *
      ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n φ : ℝ)))

/-- The unrestricted finite-volume SOS history partition function on the two-step inverse fiber
(§3.2.2 [`sec:sos-exact-fiber`]). -/
noncomputable def sosHistoryPartitionFunction (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (φ : Cube → Bool) (β : ℝ) : ℝ :=
  ∑' S : SosHistoryFiber n Θ₁ Θ₂ M φ,
    Real.exp (-β *
      ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n φ : ℝ)))

/-- The outer truncated HMSOS partition function. -/
noncomputable def hmsosOuterTruncatedPartitionFunction (n Θ₁ Θ₂ : ℕ+)
    (M J : ℕ) (φ : Cube → Bool) (β : ℝ) : ℝ :=
  ∑' H : HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ,
    Real.exp (-β *
      ((TiltedIsing.isingEnergy n H.1.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n φ : ℝ)))

/-- The iterated truncated partition function, grouped by its unique HMSOS intermediate. -/
noncomputable def sosHistoryIteratedTruncatedPartitionFunction (n Θ₁ Θ₂ : ℕ+)
    (M J : ℕ) (φ : Cube → Bool) (β : ℝ) : ℝ :=
  ∑' H : HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ,
    Real.exp (-β *
      ((TiltedIsing.isingEnergy n H.1.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n φ : ℝ))) *
      sosHmsosFiberPartitionFunction n Θ₁ Θ₂ M J H.1.1 β

/-- The unrestricted iterated SOS history partition function, grouped by the unique intermediate
HMSOS surface (Proposition 3.17 [`prop:sos-history-fiber`]). -/
noncomputable def sosHistoryIteratedPartitionFunction (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (φ : Cube → Bool) (β : ℝ) : ℝ :=
  ∑' H : HmsosOuterFiber n Θ₁ Θ₂ M φ,
    Real.exp (-β *
      ((TiltedIsing.isingEnergy n H.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n φ : ℝ))) *
      (∑' S : SosInnerFiber n Θ₁ Θ₂ M H.1,
        Real.exp (-β *
          ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
            (TiltedIsing.isingEnergy n H.1.1 : ℝ))))

private theorem sosTorusSurface_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    Finite (SosTorusSurface n Θ₁ Θ₂ M) := by
  let configs : Set (Cube → Bool) := TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
  have hconfigs : configs.Finite := TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M
  letI : Finite {σ : Cube → Bool // σ ∈ configs} := hconfigs.to_subtype
  apply Finite.of_injective
    (fun S : SosTorusSurface n Θ₁ Θ₂ M => (⟨S.1, S.2.1⟩ : {σ : Cube → Bool // σ ∈ configs}))
  intro S T hST
  have hraw : S.1 = T.1 :=
    congrArg (fun q : {σ : Cube → Bool // σ ∈ configs} => q.1) hST
  exact Subtype.ext hraw

private theorem sosHistoryFiber_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool) :
    Finite (SosHistoryFiber n Θ₁ Θ₂ M φ) := by
  letI : Finite (SosTorusSurface n Θ₁ Θ₂ M) := sosTorusSurface_finite n Θ₁ Θ₂ M
  apply Finite.of_injective (fun S : SosHistoryFiber n Θ₁ Θ₂ M φ => S.1)
  intro S T hST
  exact Subtype.ext hST

private theorem sosHistoryTruncatedFiber_finite (n Θ₁ Θ₂ : ℕ+) (M J : ℕ)
    (φ : Cube → Bool) : Finite (SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ) := by
  letI : Finite (SosTorusSurface n Θ₁ Θ₂ M) := sosTorusSurface_finite n Θ₁ Θ₂ M
  apply Finite.of_injective
    (fun S : SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ => S.1)
  intro S T hST
  exact Subtype.ext hST

private theorem hmsosTorusSurface_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    Finite (HmsosTorusSurface n Θ₁ Θ₂ M) := by
  let configs : Set (Cube → Bool) := TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
  have hconfigs : configs.Finite := TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M
  letI : Finite {σ : Cube → Bool // σ ∈ configs} := hconfigs.to_subtype
  apply Finite.of_injective
    (fun H : HmsosTorusSurface n Θ₁ Θ₂ M => (⟨H.1, H.2.1⟩ : {σ : Cube → Bool // σ ∈ configs}))
  intro H K hHK
  have hraw : H.1 = K.1 :=
    congrArg (fun q : {σ : Cube → Bool // σ ∈ configs} => q.1) hHK
  exact Subtype.ext hraw

private theorem subtypeFinite {α : Type*} [Finite α] (p : α → Prop) :
    Finite {a : α // p a} := by
  apply Finite.of_injective (fun a : {x : α // p x} => a.1)
  intro a b hab
  exact Subtype.ext hab

private theorem hmsosOuterFiber_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool) :
    Finite (HmsosOuterFiber n Θ₁ Θ₂ M φ) := by
  letI : Finite (HmsosTorusSurface n Θ₁ Θ₂ M) :=
    hmsosTorusSurface_finite n Θ₁ Θ₂ M
  change Finite {H : HmsosTorusSurface n Θ₁ Θ₂ M // tetris 0 H.1 = φ}
  exact subtypeFinite _

private theorem hmsosOuterTruncatedFiber_finite (n Θ₁ Θ₂ : ℕ+) (M J : ℕ)
    (φ : Cube → Bool) : Finite (HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ) := by
  letI : Finite (HmsosOuterFiber n Θ₁ Θ₂ M φ) :=
    hmsosOuterFiber_finite n Θ₁ Θ₂ M φ
  change Finite {H : HmsosOuterFiber n Θ₁ Θ₂ M φ // _}
  exact subtypeFinite _

private theorem sosInnerTruncatedFiber_finite (n Θ₁ Θ₂ : ℕ+) (M J : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :
    Finite (SosInnerTruncatedFiber n Θ₁ Θ₂ M J H) := by
  letI : Finite (SosTorusSurface n Θ₁ Θ₂ M) := sosTorusSurface_finite n Θ₁ Θ₂ M
  change Finite {S : SosTorusSurface n Θ₁ Θ₂ M // _}
  exact subtypeFinite _

private theorem sosHmsosFiberPartitionFunction_eq_energySum (n Θ₁ Θ₂ : ℕ+)
    (M J : ℕ) (H : HmsosTorusSurface n Θ₁ Θ₂ M) (β : ℝ) :
    sosHmsosFiberPartitionFunction n Θ₁ Θ₂ M J H β =
      ∑' S : SosInnerTruncatedFiber n Θ₁ Θ₂ M J H,
        Real.exp (-β *
          ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
            (TiltedIsing.isingEnergy n H.1 : ℝ))) := by
  classical
  letI : Finite (SosInnerTruncatedFiber n Θ₁ Θ₂ M J H) :=
    sosInnerTruncatedFiber_finite n Θ₁ Θ₂ M J H
  letI : Fintype (SosInnerTruncatedFiber n Θ₁ Θ₂ M J H) := Fintype.ofFinite _
  unfold sosHmsosFiberPartitionFunction
  simp only [tsum_fintype]
  apply Finset.sum_congr rfl
  intro S _
  have hle : TiltedIsing.isingEnergy n (tetris 1 S.1.1) ≤
      TiltedIsing.isingEnergy n S.1.1 :=
    TiltedIsing.Impl.Tetris.isingEnergy_tetris_le n Θ₁ Θ₂ M S.1.1 S.1.2.1 1
  have hcast :
      ((TiltedIsing.isingEnergy n S.1.1 -
        TiltedIsing.isingEnergy n (tetris 1 S.1.1) : ℕ) : ℝ) =
        (TiltedIsing.isingEnergy n S.1.1 : ℝ) -
          (TiltedIsing.isingEnergy n (tetris 1 S.1.1) : ℝ) := by
    rw [Nat.cast_sub hle]
  change Real.exp (-β *
      ((TiltedIsing.isingEnergy n S.1.1 -
        TiltedIsing.isingEnergy n (tetris 1 S.1.1) : ℕ) : ℝ)) = _
  rw [hcast, S.2.1]

private theorem sosInnerFiber_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) : Finite (SosInnerFiber n Θ₁ Θ₂ M H) := by
  letI : Finite (SosTorusSurface n Θ₁ Θ₂ M) := sosTorusSurface_finite n Θ₁ Θ₂ M
  change Finite {S : SosTorusSurface n Θ₁ Θ₂ M // _}
  exact subtypeFinite _

private noncomputable def sosHistoryIntermediateEquiv (n Θ₁ Θ₂ : ℕ+) (M J : ℕ) (φ : Cube → Bool) :
    SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ ≃
      Σ H : HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ,
        SosInnerTruncatedFiber n Θ₁ Θ₂ M J H.1.1 where
  toFun S := by
    let Hcfg := tetris 1 S.1.1
    have hHCarrier : Hcfg ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
      tetris_mem_tiltedConfigs n Θ₁ Θ₂ M S.1.1 S.1.2.1 1
    have hHmsos : IsHMSOSSurface Hcfg :=
      tetrisOneOfSos_isHMSOS n Θ₁ Θ₂ M S.1.1 S.1.2.1 S.1.2.2
    let Hsurface : HmsosTorusSurface n Θ₁ Θ₂ M := ⟨Hcfg, ⟨hHCarrier, hHmsos⟩⟩
    let Houter : HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ :=
      ⟨⟨Hsurface, S.2.1⟩, S.2.2.1⟩
    exact ⟨Houter, ⟨S.1, ⟨rfl, S.2.2.2⟩⟩⟩
  invFun P := by
    let S := P.2
    have hhistory : tetris 0 (tetris 1 S.1.1) = φ := by
      rw [S.2.1]
      exact P.1.1.2
    have houter : T1FiberTruncation φ (tetris 1 S.1.1) J := by
      simpa [S.2.1] using P.1.2
    have hinner : T2FiberTruncation (tetris 1 S.1.1) S.1.1 J := by
      simpa [S.2.1] using S.2.2
    exact ⟨S.1, ⟨hhistory, ⟨houter, hinner⟩⟩⟩
  left_inv S := Subtype.ext rfl
  right_inv P := by
    rcases P with ⟨H, S⟩
    rcases H with ⟨⟨⟨Hcfg, hHbase⟩, hOuterEq⟩, hOuterCut⟩
    rcases S with ⟨Sbase, ⟨hStep, hInnerCut⟩⟩
    cases hStep
    apply Sigma.ext
    · apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      rfl
    · exact HEq.rfl

private noncomputable def sosHistoryIntermediateEquivUnrestricted
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool) :
    SosHistoryFiber n Θ₁ Θ₂ M φ ≃
      Σ H : HmsosOuterFiber n Θ₁ Θ₂ M φ, SosInnerFiber n Θ₁ Θ₂ M H.1 where
  toFun S := by
    let Hcfg := tetris 1 S.1.1
    have hHCarrier : Hcfg ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
      tetris_mem_tiltedConfigs n Θ₁ Θ₂ M S.1.1 S.1.2.1 1
    have hHmsos : IsHMSOSSurface Hcfg :=
      tetrisOneOfSos_isHMSOS n Θ₁ Θ₂ M S.1.1 S.1.2.1 S.1.2.2
    let Hsurface : HmsosTorusSurface n Θ₁ Θ₂ M := ⟨Hcfg, ⟨hHCarrier, hHmsos⟩⟩
    let Houter : HmsosOuterFiber n Θ₁ Θ₂ M φ := ⟨Hsurface, S.2⟩
    exact ⟨Houter, ⟨S.1, rfl⟩⟩
  invFun P := by
    have hhistory : tetris 0 (tetris 1 P.2.1.1) = φ := by
      rw [P.2.2]
      exact P.1.2
    exact ⟨P.2.1, hhistory⟩
  left_inv S := Subtype.ext rfl
  right_inv P := by
    rcases P with ⟨H, S⟩
    rcases H with ⟨⟨Hcfg, hHbase⟩, hOuterEq⟩
    rcases S with ⟨Sbase, hStep⟩
    cases hStep
    apply Sigma.ext
    · apply Subtype.ext
      apply Subtype.ext
      rfl
    · exact HEq.rfl

private def sosHistoryTruncationEquiv (n Θ₁ Θ₂ : ℕ+) (M J : ℕ) (φ : Cube → Bool)
    (hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hφmono : IsMonotoneSurface φ) (hJ : sosHistoryFiberCutoff n M ≤ J) :
    SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ ≃ SosHistoryFiber n Θ₁ Θ₂ M φ where
  toFun S := ⟨S.1, S.2.1⟩
  invFun S := ⟨S.1, ⟨S.2, by
    have hcut := sosHistoryFiber_cutoff_bound n Θ₁ Θ₂ M φ hφCarrier hφmono S
    exact ⟨fiberTruncation_mono hJ
        (by simpa [T1FiberTruncation] using hcut.1),
      fiberTruncation_mono hJ (by simpa [T2FiberTruncation] using hcut.2)⟩⟩⟩
  left_inv S := Subtype.ext rfl
  right_inv S := Subtype.ext rfl

private theorem sosHistoryTruncatedPartitionFunction_eq_of_large_cutoff
    (n Θ₁ Θ₂ : ℕ+) (M J : ℕ) (φ : Cube → Bool) (β : ℝ)
    (hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hφmono : IsMonotoneSurface φ) (hJ : sosHistoryFiberCutoff n M ≤ J) :
    sosHistoryTruncatedPartitionFunction n Θ₁ Θ₂ M J φ β =
      sosHistoryPartitionFunction n Θ₁ Θ₂ M φ β := by
  classical
  letI : Finite (SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ) :=
    sosHistoryTruncatedFiber_finite n Θ₁ Θ₂ M J φ
  letI : Finite (SosHistoryFiber n Θ₁ Θ₂ M φ) :=
    sosHistoryFiber_finite n Θ₁ Θ₂ M φ
  letI : Fintype (SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ) := Fintype.ofFinite _
  letI : Fintype (SosHistoryFiber n Θ₁ Θ₂ M φ) := Fintype.ofFinite _
  let e := sosHistoryTruncationEquiv n Θ₁ Θ₂ M J φ hφCarrier hφmono hJ
  unfold sosHistoryTruncatedPartitionFunction sosHistoryPartitionFunction
  rw [tsum_fintype, tsum_fintype]
  exact Fintype.sum_equiv e
    (fun S => Real.exp (-β *
      ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n φ : ℝ))))
    (fun S => Real.exp (-β *
      ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n φ : ℝ))))
    (by intro S; rfl)

private theorem sosHistoryPartitionFunction_eq_iterated
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool) (β : ℝ) :
    sosHistoryPartitionFunction n Θ₁ Θ₂ M φ β =
      sosHistoryIteratedPartitionFunction n Θ₁ Θ₂ M φ β := by
  classical
  letI : Finite (SosHistoryFiber n Θ₁ Θ₂ M φ) :=
    sosHistoryFiber_finite n Θ₁ Θ₂ M φ
  letI : Finite (HmsosOuterFiber n Θ₁ Θ₂ M φ) :=
    hmsosOuterFiber_finite n Θ₁ Θ₂ M φ
  letI : ∀ H : HmsosOuterFiber n Θ₁ Θ₂ M φ,
      Finite (SosInnerFiber n Θ₁ Θ₂ M H.1) := by
    intro H
    exact sosInnerFiber_finite n Θ₁ Θ₂ M H.1
  letI : Fintype (SosHistoryFiber n Θ₁ Θ₂ M φ) := Fintype.ofFinite _
  letI : Fintype (HmsosOuterFiber n Θ₁ Θ₂ M φ) := Fintype.ofFinite _
  letI : ∀ H : HmsosOuterFiber n Θ₁ Θ₂ M φ,
      Fintype (SosInnerFiber n Θ₁ Θ₂ M H.1) := fun H => Fintype.ofFinite _
  let e := sosHistoryIntermediateEquivUnrestricted n Θ₁ Θ₂ M φ
  have hsplit (H : HmsosOuterFiber n Θ₁ Θ₂ M φ)
      (S : SosInnerFiber n Θ₁ Θ₂ M H.1) :
      Real.exp (-β *
        ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
          (TiltedIsing.isingEnergy n φ : ℝ))) =
        Real.exp (-β *
          ((TiltedIsing.isingEnergy n H.1.1 : ℝ) -
            (TiltedIsing.isingEnergy n φ : ℝ))) *
          Real.exp (-β *
            ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
              (TiltedIsing.isingEnergy n H.1.1 : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold sosHistoryPartitionFunction sosHistoryIteratedPartitionFunction
  simp only [tsum_fintype]
  calc
    (∑ S : SosHistoryFiber n Θ₁ Θ₂ M φ,
        Real.exp (-β *
          ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
            (TiltedIsing.isingEnergy n φ : ℝ)))) =
      ∑ P : Σ H : HmsosOuterFiber n Θ₁ Θ₂ M φ,
          SosInnerFiber n Θ₁ Θ₂ M H.1,
        Real.exp (-β *
          ((TiltedIsing.isingEnergy n P.2.1.1 : ℝ) -
            (TiltedIsing.isingEnergy n φ : ℝ))) := by
      exact Fintype.sum_equiv e _ _ (by intro S; rfl)
    _ = ∑ H : HmsosOuterFiber n Θ₁ Θ₂ M φ,
          ∑ S : SosInnerFiber n Θ₁ Θ₂ M H.1,
            Real.exp (-β *
              ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
                (TiltedIsing.isingEnergy n φ : ℝ))) := by
      rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    _ = ∑ H : HmsosOuterFiber n Θ₁ Θ₂ M φ,
          Real.exp (-β *
            ((TiltedIsing.isingEnergy n H.1.1 : ℝ) -
              (TiltedIsing.isingEnergy n φ : ℝ))) *
            ∑ S : SosInnerFiber n Θ₁ Θ₂ M H.1,
              Real.exp (-β *
                ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
                  (TiltedIsing.isingEnergy n H.1.1 : ℝ))) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro H _
      apply Finset.sum_congr rfl
      intro S _
      exact hsplit H S

/-- Finite-volume sorting-fiber restrictions increase to all histories. The slab bounds on the
horizontal sorting fibers give a uniform finite cutoff in each fixed tilted carrier, and the
nonnegative partition sums therefore converge by eventual equality (the proof of Proposition 3.17 [`prop:sos-history-fiber`]). -/
theorem sosHistoryFiber_truncationLimit (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hφmono : IsMonotoneSurface φ) :
    (∀ J, ∀ S : SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ,
      ∃ S' : SosHistoryTruncatedFiber n Θ₁ Θ₂ M (J + 1) φ, S'.1 = S.1) ∧
    (∀ S : SosHistoryFiber n Θ₁ Θ₂ M φ,
      ∃ J, ∃ S' : SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ, S'.1 = S.1) ∧
    (∀ β : ℝ,
      Tendsto (fun J => sosHistoryTruncatedPartitionFunction n Θ₁ Θ₂ M J φ β)
        atTop (nhds (sosHistoryPartitionFunction n Θ₁ Θ₂ M φ β))) ∧
    (∀ β : ℝ,
        sosHistoryPartitionFunction n Θ₁ Θ₂ M φ β =
          sosHistoryIteratedPartitionFunction n Θ₁ Θ₂ M φ β) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J S
    refine ⟨⟨S.1, ⟨S.2.1, ?_⟩⟩, ?_⟩
    · exact ⟨fiberTruncation_mono (Nat.le_succ J) S.2.2.1,
        fiberTruncation_mono (Nat.le_succ J) S.2.2.2⟩
    · exact Subtype.ext rfl
  · intro S
    let J : ℕ := sosHistoryFiberCutoff n M
    have hcut := sosHistoryFiber_cutoff_bound n Θ₁ Θ₂ M φ hφCarrier hφmono S
    refine ⟨J, ⟨S.1, ⟨S.2, hcut⟩⟩, ?_⟩
    exact Subtype.ext rfl
  · intro β
    have hevent : ∀ᶠ J : ℕ in atTop,
        sosHistoryTruncatedPartitionFunction n Θ₁ Θ₂ M J φ β =
          sosHistoryPartitionFunction n Θ₁ Θ₂ M φ β := by
      filter_upwards [eventually_ge_atTop (sosHistoryFiberCutoff n M)] with J hJ
      exact sosHistoryTruncatedPartitionFunction_eq_of_large_cutoff
        n Θ₁ Θ₂ M J φ β hφCarrier hφmono hJ
    have hevent' : ∀ᶠ J : ℕ in atTop,
        sosHistoryPartitionFunction n Θ₁ Θ₂ M φ β =
          sosHistoryTruncatedPartitionFunction n Θ₁ Θ₂ M J φ β := by
      filter_upwards [hevent] with J hJ
      exact hJ.symm
    exact Tendsto.congr' hevent' tendsto_const_nhds
  · intro β
    exact sosHistoryPartitionFunction_eq_iterated n Θ₁ Θ₂ M φ β

/-- Group the truncated SOS history sum by its unique intermediate HMSOS surface. The two
energy differences telescope exactly across that intermediate (the proof of Proposition 3.17 [`prop:sos-history-fiber`]). -/
theorem sosHistoryFiber_partitionByIntermediate (n Θ₁ Θ₂ : ℕ+) (M J : ℕ)
    (φ : Cube → Bool) (β : ℝ)
    (_hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (_hφmono : IsMonotoneSurface φ) :
    sosHistoryTruncatedPartitionFunction n Θ₁ Θ₂ M J φ β =
      sosHistoryIteratedTruncatedPartitionFunction n Θ₁ Θ₂ M J φ β := by
  classical
  letI : Finite (SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ) :=
    sosHistoryTruncatedFiber_finite n Θ₁ Θ₂ M J φ
  letI : Finite (HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ) :=
    hmsosOuterTruncatedFiber_finite n Θ₁ Θ₂ M J φ
  letI : ∀ H : HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ,
      Finite (SosInnerTruncatedFiber n Θ₁ Θ₂ M J H.1.1) := by
    intro H
    exact sosInnerTruncatedFiber_finite n Θ₁ Θ₂ M J H.1.1
  letI : Fintype (SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ) := Fintype.ofFinite _
  letI : Fintype (HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ) := Fintype.ofFinite _
  letI : ∀ H : HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ,
      Fintype (SosInnerTruncatedFiber n Θ₁ Θ₂ M J H.1.1) := fun H => Fintype.ofFinite _
  let e := sosHistoryIntermediateEquiv n Θ₁ Θ₂ M J φ
  have hsplit (H : HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ)
      (S : SosInnerTruncatedFiber n Θ₁ Θ₂ M J H.1.1) :
      Real.exp (-β *
        ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
          (TiltedIsing.isingEnergy n φ : ℝ))) =
        Real.exp (-β *
          ((TiltedIsing.isingEnergy n H.1.1.1 : ℝ) -
            (TiltedIsing.isingEnergy n φ : ℝ))) *
          Real.exp (-β *
            ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
              (TiltedIsing.isingEnergy n H.1.1.1 : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold sosHistoryTruncatedPartitionFunction sosHistoryIteratedTruncatedPartitionFunction
  simp only [tsum_fintype]
  calc
    (∑ S : SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ,
        Real.exp (-β *
          ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
            (TiltedIsing.isingEnergy n φ : ℝ)))) =
      ∑ P : Σ H : HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ,
          SosInnerTruncatedFiber n Θ₁ Θ₂ M J H.1.1,
        Real.exp (-β *
          ((TiltedIsing.isingEnergy n P.2.1.1 : ℝ) -
            (TiltedIsing.isingEnergy n φ : ℝ))) := by
      exact Fintype.sum_equiv e _ _ (by intro S; rfl)
    _ = ∑ H : HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ,
          ∑ S : SosInnerTruncatedFiber n Θ₁ Θ₂ M J H.1.1,
            Real.exp (-β *
              ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
                (TiltedIsing.isingEnergy n φ : ℝ))) := by
      rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    _ = ∑ H : HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ,
          Real.exp (-β *
            ((TiltedIsing.isingEnergy n H.1.1.1 : ℝ) -
              (TiltedIsing.isingEnergy n φ : ℝ))) *
            ∑ S : SosInnerTruncatedFiber n Θ₁ Θ₂ M J H.1.1,
              Real.exp (-β *
                ((TiltedIsing.isingEnergy n S.1.1 : ℝ) -
                  (TiltedIsing.isingEnergy n H.1.1.1 : ℝ))) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro H _
      apply Finset.sum_congr rfl
      intro S _
      exact hsplit H S
    _ = ∑ H : HmsosOuterTruncatedFiber n Θ₁ Θ₂ M J φ,
          Real.exp (-β *
            ((TiltedIsing.isingEnergy n H.1.1.1 : ℝ) -
              (TiltedIsing.isingEnergy n φ : ℝ))) *
            sosHmsosFiberPartitionFunction n Θ₁ Θ₂ M J H.1.1 β := by
      apply Finset.sum_congr rfl
      intro H _
      rw [sosHmsosFiberPartitionFunction_eq_energySum n Θ₁ Θ₂ M J H.1.1 β]
      simp only [tsum_fintype]

/-!
## `sosHistoryFiber_truncationLimit`

```lean
theorem sosHistoryFiber_truncationLimit (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hφmono : IsMonotoneSurface φ) :
    (∀ J, ∀ S : SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ,
      ∃ S' : SosHistoryTruncatedFiber n Θ₁ Θ₂ M (J + 1) φ, S'.1 = S.1) ∧
    (∀ S : SosHistoryFiber n Θ₁ Θ₂ M φ,
      ∃ J, ∃ S' : SosHistoryTruncatedFiber n Θ₁ Θ₂ M J φ, S'.1 = S.1) ∧
    (∀ β : ℝ,
      Tendsto (fun J => sosHistoryTruncatedPartitionFunction n Θ₁ Θ₂ M J φ β)
        atTop (nhds (sosHistoryPartitionFunction n Θ₁ Θ₂ M φ β))) ∧
    (∀ β : ℝ,
        sosHistoryPartitionFunction n Θ₁ Θ₂ M φ β =
          sosHistoryIteratedPartitionFunction n Θ₁ Θ₂ M φ β)
```

* Source quantifiers “for each finite-volume setup and monotone `φ`” appear as the binders `n Θ₁ Θ₂ M φ` together with `hφCarrier` and `hφmono`.
* The universal cutoff `J` and one-step inclusion are the first conjunct.
* Coverage of every unrestricted two-step history by some finite cutoff is the second conjunct.
* Convergence of the truncated sums at every `β` is the third conjunct.
* The iterated identity at the unrestricted limit (`J = ∞`) is the fourth conjunct.
* The outer cutoff is on `fiber 0` (`x₁`) and the inner cutoff reuses `T2FiberTruncation` on `fiber 1` (`x₂`) from `FiberPartition.lean`, each relative to its immediate reference.
* Source: the proof of Proposition 3.17 [`prop:sos-history-fiber`]; the cutoff definition is eq. (2.10) [`eq:fiber-truncation`].
-/

/-- Each fixed truncated history has nonnegative weight for nonnegative inverse temperature. -/
theorem sosHistoryTruncatedPartitionFunction_nonneg (n Θ₁ Θ₂ : ℕ+)
    (M J : ℕ) (φ : Cube → Bool) (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ sosHistoryTruncatedPartitionFunction n Θ₁ Θ₂ M J φ β := by
  classical
  unfold sosHistoryTruncatedPartitionFunction
  positivity

end TiltedIsing.Impl.Sos

end
