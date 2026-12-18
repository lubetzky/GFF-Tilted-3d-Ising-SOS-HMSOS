-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalPalmDiagonalLaw
public import TiltedIsing.Impl.Transfer.PhysicalHmsosFrozenLaw
public import TiltedIsing.Impl.Transfer.PhysicalHmsosRgMatching
public import TiltedIsing.Impl.Transfer.PhysicalHmsosRootAverageNode

import Mathlib.Tactic

/-!
# Companion facts for the physical Palm law

The representative-independence fact is the diagonal-translation convention in
§6.2.3 [`sec:hmsos-rooting`].  The Gibbs-law rewrite uses the exact
normalization identity at §6.2.3 [`sec:hmsos-rooting`], and the RG regime package uses the
quantifiers at §4.1.1 [`sec:canonical-extension`]; §6.2.3 [`sec:hmsos-rooting`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open TiltedIsing.Impl.Sos
open MeasureTheory
open scoped Classical ENNReal

private theorem palmCompanion_rootingPlaquetteEdge_translateCube
    (c v : Cube) (i : Fin 3) :
    plaquetteEdge (c + v) i =
      translateSurfaceEdge (diagProj v) (plaquetteEdge c i) := by
  have hp : diagProj (c + v) = diagProj c + diagProj v := by
    rcases c with ⟨x, y, z⟩
    rcases v with ⟨a, b, d⟩
    change (x + a - (z + d), y + b - (z + d)) =
      (x - z, y - z) + (a - d, b - d)
    ext <;> dsimp <;> omega
  have hb (p t : HexCoord) :
      translateHex t (blackVertex p) = blackVertex (p + t) := by
    rcases p with ⟨x, y⟩
    rcases t with ⟨a, b⟩
    rfl
  have hw (p t : HexCoord) :
      translateHex t (whiteVertex p) = whiteVertex (p + t) := by
    rcases p with ⟨x, y⟩
    rcases t with ⟨a, b⟩
    rfl
  fin_cases i <;>
    simp only [plaquetteEdge, translateSurfaceEdge, hp, hb, hw] <;>
    congr 1 <;> ext <;> simp [Prod.add_def] <;> abel

private theorem palmCompanion_translateSurfaceEdge_zero
    (e : HexVertex × HexVertex) : translateSurfaceEdge (0, 0) e = e := by
  rcases e with ⟨u, w⟩
  rcases u with ⟨p, bp⟩
  rcases w with ⟨q, bq⟩
  simp [translateSurfaceEdge, translateHex]

private theorem palmCompanion_period₁_int (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (x y q : ℤ) :
    H (x + q * ((n : ℕ) : ℤ), y) = H (x, y) - q * ((Θ₁ : ℕ) : ℤ) := by
  rcases hH with ⟨hperiod, _⟩
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hs := (hperiod (x + (k : ℤ) * ((n : ℕ) : ℤ), y)).1
      have hx : x + (k + 1) * ((n : ℕ) : ℤ) =
          x + (k : ℤ) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ) := by ring
      rw [hx, hs, ih]
      ring
  | pred k ih =>
      let x' := x + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ)
      have hs := (hperiod (x', y)).1
      have hx : x' + ((n : ℕ) : ℤ) = x + (- (k : ℤ)) * ((n : ℕ) : ℤ) := by
        dsimp [x']
        ring
      rw [hx] at hs
      have htarget : H (x', y) =
          H (x + (- (k : ℤ)) * ((n : ℕ) : ℤ), y) + ((Θ₁ : ℕ) : ℤ) := by
        linarith
      rw [htarget, ih]
      ring

private theorem palmCompanion_period₂_int (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (x y q : ℤ) :
    H (x, y + q * ((n : ℕ) : ℤ)) = H (x, y) - q * ((Θ₂ : ℕ) : ℤ) := by
  rcases hH with ⟨hperiod, _⟩
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hs := (hperiod (x, y + (k : ℤ) * ((n : ℕ) : ℤ))).2
      have hy : y + (k + 1) * ((n : ℕ) : ℤ) =
          y + (k : ℤ) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ) := by ring
      rw [hy, hs, ih]
      ring
  | pred k ih =>
      let y' := y + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ)
      have hs := (hperiod (x, y')).2
      have hy : y' + ((n : ℕ) : ℤ) = y + (- (k : ℤ)) * ((n : ℕ) : ℤ) := by
        dsimp [y']
        ring
      rw [hy] at hs
      have htarget : H (x, y') =
          H (x, y + (- (k : ℤ)) * ((n : ℕ) : ℤ)) + ((Θ₂ : ℕ) : ℤ) := by
        linarith
      rw [htarget, ih]
      ring

private theorem palmCompanion_normalize (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (x y : ℤ) :
    H (x, y) = H (x % ((n : ℕ) : ℤ), y % ((n : ℕ) : ℤ)) -
      (x / ((n : ℕ) : ℤ)) * ((Θ₁ : ℕ) : ℤ) -
      (y / ((n : ℕ) : ℤ)) * ((Θ₂ : ℕ) : ℤ) := by
  let N : ℤ := ((n : ℕ) : ℤ)
  let A : ℤ := ((Θ₁ : ℕ) : ℤ)
  let B : ℤ := ((Θ₂ : ℕ) : ℤ)
  have hx : x % N + (x / N) * N = x := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv x N
  have hy : y % N + (y / N) * N = y := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv y N
  have hpx := palmCompanion_period₁_int n Θ₁ Θ₂ H hH (x % N) y (x / N)
  have hpy := palmCompanion_period₂_int n Θ₁ Θ₂ H hH (x % N) (y % N) (y / N)
  have h₁ : H (x, y) = H (x % N, y) - (x / N) * A := by
    simpa only [N, A, hx] using hpx
  have h₂ : H (x % N, y) = H (x % N, y % N) - (y / N) * B := by
    simpa only [N, B, hy] using hpy
  rw [h₁, h₂]
  dsimp [N, A, B]
  ring

private theorem physicalPalmRoot_countable (n Θ₁ Θ₂ : ℕ+) :
    Countable (PhysicalHmsosRoot n Θ₁ Θ₂) := by
  classical
  let code : PhysicalHmsosRoot n Θ₁ Θ₂ → (Fin (n : ℕ) × Fin (n : ℕ) → ℤ) :=
    fun H p => H.1 ((p.1 : ℕ), (p.2 : ℕ))
  letI : Countable (Fin (n : ℕ) × Fin (n : ℕ) → ℤ) := by infer_instance
  have hinj : Function.Injective code := by
    intro H K hcode
    apply Subtype.ext
    funext xy
    rcases xy with ⟨x, y⟩
    let N : ℤ := ((n : ℕ) : ℤ)
    have hNpos : 0 < N := by dsimp [N]; exact_mod_cast n.2
    have hx0 : 0 ≤ x % N := Int.emod_nonneg _ hNpos.ne'
    have hxN : x % N < N := Int.emod_lt_of_pos _ hNpos
    have hy0 : 0 ≤ y % N := Int.emod_nonneg _ hNpos.ne'
    have hyN : y % N < N := Int.emod_lt_of_pos _ hNpos
    have hxNat : (x % N).toNat < (n : ℕ) := by
      have hlt : ((x % N).toNat : ℤ) < ((n : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hx0]
        exact hxN
      exact_mod_cast hlt
    have hyNat : (y % N).toNat < (n : ℕ) := by
      have hlt : ((y % N).toNat : ℤ) < ((n : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hy0]
        exact hyN
      exact_mod_cast hlt
    let ix : Fin (n : ℕ) := ⟨(x % N).toNat, hxNat⟩
    let iy : Fin (n : ℕ) := ⟨(y % N).toNat, hyNat⟩
    have hcell : H.1 (x % N, y % N) = K.1 (x % N, y % N) := by
      have h := congrFun hcode (ix, iy)
      simpa [code, ix, iy, Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0] using h
    rw [palmCompanion_normalize n Θ₁ Θ₂ H.1 H.2.1 x y,
      palmCompanion_normalize n Θ₁ Θ₂ K.1 K.2.1 x y, hcell]
  exact hinj.countable

/-- Diagonal cube translation leaves the projected interface edges unchanged.
This is the orbit-representative invariance needed by the actual Palm
observation (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalPalm_surfacePlaquetteImage_diagonalTranslate
    (σ : Cube → Bool) (k : ℤ) :
    surfacePlaquetteImage (physicalHmsosCubeTranslate (k, k, k) σ) =
      surfacePlaquetteImage σ := by
  have hproj : diagProj (k, k, k) = (0, 0) := by
    ext <;> simp [diagProj]
  apply Set.ext
  intro e
  constructor
  · rintro ⟨⟨⟨c, i⟩, hc⟩, he⟩
    let c₀ := c - (k, k, k)
    dsimp [IsSurfacePlaquette] at hc
    have hbase : σ c₀ = true := by
      simpa [physicalHmsosCubeTranslate, c₀] using hc.1
    have htop : σ (c₀ + TiltedIsing.unitVec i) = false := by
      have h := hc.2
      have hcoord : c + TiltedIsing.unitVec i - (k, k, k) =
          c₀ + TiltedIsing.unitVec i := by
        dsimp [c₀]
        abel
      rw [physicalHmsosCubeTranslate, hcoord] at h
      exact h
    have hshift : c₀ + (k, k, k) = c := by
      dsimp [c₀]
      abel
    have hedge : plaquetteEdge c i = plaquetteEdge c₀ i := by
      calc
        plaquetteEdge c i =
            translateSurfaceEdge (0, 0) (plaquetteEdge c₀ i) := by
          rw [← hshift, palmCompanion_rootingPlaquetteEdge_translateCube, hproj]
        _ = plaquetteEdge c₀ i := palmCompanion_translateSurfaceEdge_zero _
    refine ⟨⟨⟨c₀, i⟩, ⟨hbase, htop⟩⟩, ?_⟩
    calc
      surfacePlaquetteEdge σ ⟨⟨c₀, i⟩, ⟨hbase, htop⟩⟩ = plaquetteEdge c₀ i := rfl
      _ = plaquetteEdge c i := hedge.symm
      _ = e := by simpa [surfacePlaquetteEdge] using he
  · rintro ⟨⟨⟨c, i⟩, hc⟩, he⟩
    let c₁ := c + (k, k, k)
    dsimp [IsSurfacePlaquette] at hc
    have hbase : physicalHmsosCubeTranslate (k, k, k) σ c₁ = true := by
      change σ (c₁ - (k, k, k)) = true
      have hcoord : c₁ - (k, k, k) = c := by
        dsimp [c₁]
        abel
      rw [hcoord]
      exact hc.1
    have htop : physicalHmsosCubeTranslate (k, k, k) σ
        (c₁ + TiltedIsing.unitVec i) = false := by
      change σ (c₁ + TiltedIsing.unitVec i - (k, k, k)) = false
      have hcoord : c₁ + TiltedIsing.unitVec i - (k, k, k) =
          c + TiltedIsing.unitVec i := by
        dsimp [c₁]
        abel
      rw [hcoord]
      exact hc.2
    have hedge : plaquetteEdge c₁ i = plaquetteEdge c i := by
      calc
        plaquetteEdge c₁ i =
            translateSurfaceEdge (0, 0) (plaquetteEdge c i) := by
          dsimp [c₁]
          rw [palmCompanion_rootingPlaquetteEdge_translateCube, hproj]
        _ = plaquetteEdge c i := palmCompanion_translateSurfaceEdge_zero _
    refine ⟨⟨⟨c₁, i⟩, ⟨hbase, htop⟩⟩, ?_⟩
    calc
      surfacePlaquetteEdge (physicalHmsosCubeTranslate (k, k, k) σ)
          ⟨⟨c₁, i⟩, ⟨hbase, htop⟩⟩ = plaquetteEdge c₁ i := rfl
      _ = plaquetteEdge c i := hedge
      _ = e := by simpa [surfacePlaquetteEdge] using he

/-- The matching recorded by `physicalPalmDiagonalObservation` is independent
of the chosen height representative of its diagonal orbit. -/
theorem physicalPalmDiagonalObservation_representative
    {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    (decorate : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → Decoration)
    (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂)
    (hH : Quotient.mk _ H = q) :
    (physicalPalmDiagonalObservation decorate q).1 =
      fun e => decide (e ∈ surfacePlaquetteImage (rootingT1Config H.1)) := by
  classical
  have hOutH : Quotient.mk _ q.out = Quotient.mk _ H := q.out_eq.trans hH.symm
  have hrel : (physicalHmsosDiagonalSetoid n Θ₁ Θ₂).r q.out H :=
    Quotient.exact hOutH
  rcases hrel with ⟨k, hk⟩
  have hheightQ : q.out.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    exact (Set.ext_iff.mp (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂)
      q.out.1).mp q.out.2
  have hclass := (physicalHmsos_class_identification n Θ₁ Θ₂ q.out.1).2
    (k, k, k) hheightQ
  have hconfig : rootingT1Config H.1 =
      physicalHmsosCubeTranslate (k, k, k) (rootingT1Config q.out.1) := by
    rw [hk]
    exact hclass.2
  have himage := physicalPalm_surfacePlaquetteImage_diagonalTranslate
    (rootingT1Config q.out.1) k
  funext e
  change decide (e ∈ surfacePlaquetteImage (rootingT1Config q.out.1)) =
    decide (e ∈ surfacePlaquetteImage (rootingT1Config H.1))
  rw [hconfig, himage]

/-- A concrete compact positive slope set used to instantiate the RG matching
factorization at slope `(1/3,1/3)` (§4.1.1 [`sec:canonical-extension`]; §6.2.3 [`sec:hmsos-rooting`]). -/
def physicalPalmRgExampleSlopes : Set (ℝ × ℝ) := {(1 / 3, 1 / 3)}

/-- The singleton slope range is compact and lies in the positive quadrant. -/
theorem physicalPalmRgExampleSlopes_compactPositive :
    CompactPositiveSlopes physicalPalmRgExampleSlopes := by
  refine ⟨isCompact_singleton, ?_⟩
  intro p hp
  have hp' : p = (1 / 3, 1 / 3) := Set.mem_singleton_iff.mp hp
  rw [hp']
  norm_num

/-- The exact RG-factor sampling identity in one explicit admissible regime:
period `1200`, windings `400,400`, and compact slope set `{(1/3,1/3)}`.
The large-radius premise is retained as the exact parameter requirement from
the source; all geometric regime conditions are discharged here. -/
theorem physicalPalmRgFactor_example
    (β : ℝ) (hβ : 0 < β) (hR : 2 ≤ historyRadius β)
    (p : RootingVolumeExactPreimageSum 1200 400 400) :
    physicalHmsosSectorMass β p.1 =
        (canonicalCompletion physicalPalmRgExampleSlopes
          physicalPalmRgExampleSlopes_compactPositive β hR p.1.1).toReal /
          (∑' M : RootingVolumeTorusTiling 1200 400 400,
            (canonicalCompletion physicalPalmRgExampleSlopes
              physicalPalmRgExampleSlopes_compactPositive β hR M.1).toReal) ∧
      physicalHmsosCompleteFiberMass β p =
        physicalHmsosHeightClassWeight β 1200 400 400 p.2.1 /
          (canonicalCompletion physicalPalmRgExampleSlopes
            physicalPalmRgExampleSlopes_compactPositive β hR p.1.1).toReal := by
  exact physicalHmsosSampling_eq_rgFactor physicalPalmRgExampleSlopes
    physicalPalmRgExampleSlopes_compactPositive
    (n := 1200) (Θ₁ := 400) (Θ₂ := 400)
    (by norm_num) (by norm_num [physicalPalmRgExampleSlopes]) β hR hβ p

/-- The physical root expectation is the integral under the frozen HMSOS law,
with a zero extension off the rooted support.  The source law identification
is at §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosExpectation_eq_hmsosLaw_integral
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ)
    (hf : ∃ B : ℝ, ∀ H, ‖f H‖ ≤ B) :
    physicalHmsosExpectation β f =
      ∫ H, (if hH : H ∈ physicalHmsosRootedHeights n Θ₁ Θ₂
        then f ⟨H, hH⟩ else 0) ∂ TiltedIsing.hmsosLaw β n Θ₁ Θ₂ := by
  classical
  letI : Countable (PhysicalHmsosRoot n Θ₁ Θ₂) :=
    physicalPalmRoot_countable n Θ₁ Θ₂
  let F : (ℤ × ℤ → ℤ) → ℝ := fun H =>
    if hH : H ∈ physicalHmsosRootedHeights n Θ₁ Θ₂ then f ⟨H, hH⟩ else 0
  let w : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ := physicalHmsosAtomWeight β n Θ₁ Θ₂
  let c : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ≥0∞ := fun H => ENNReal.ofReal (w H)
  have hsNorm : Summable (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
      w H * ‖f H‖) := by
    obtain ⟨B, hB⟩ := hf
    have hBound : ∃ B : ℝ, ∀ H : PhysicalHmsosRoot n Θ₁ Θ₂,
        ‖(‖f H‖ : ℝ)‖ ≤ B := by
      refine ⟨B, ?_⟩
      intro H
      simpa only [Real.norm_eq_abs, abs_abs] using hB H
    simpa only [w] using
      physicalHmsosRootObservable_summable β hβ (fun H => ‖f H‖) hBound
  have hc : ∀ H : PhysicalHmsosRoot n Θ₁ Θ₂, c H ≠ ⊤ := by
    intro H
    exact ENNReal.ofReal_ne_top
  have hsumDirac :
      ∫ x, F x ∂ Measure.sum (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
        c H • Measure.dirac H.1) = ∑' H, w H * f H := by
    have hcoeff : ∀ H : PhysicalHmsosRoot n Θ₁ Θ₂, (c H).toReal = w H := by
      intro H
      change (ENNReal.ofReal (Real.exp (-β *
        (physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ)))).toReal =
          Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ))
      rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
    have hF : ∀ H : PhysicalHmsosRoot n Θ₁ Θ₂, F H.1 = f H := by
      intro H
      simp [F, H.2]
    have hsum : Summable (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
        (c H).toReal * ‖F H.1‖) := by
      simpa only [hcoeff, hF] using hsNorm
    calc
      ∫ x, F x ∂ Measure.sum (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
          c H • Measure.dirac H.1) =
          ∑' H, (c H).toReal • F H.1 :=
        MeasureTheory.integral_sum_dirac_eq_tsum hc hsum
      _ = ∑' H, w H * f H := by
        apply tsum_congr
        intro H
        rw [hcoeff H, hF H, smul_eq_mul]
  have hnormalizer :
      (∑' H : PhysicalHmsosRoot n Θ₁ Θ₂, c H).toReal =
        physicalHmsosAtomPartition β n Θ₁ Θ₂ := by
    have hZ : (∑' H : PhysicalHmsosRoot n Θ₁ Θ₂,
        ENNReal.ofReal (physicalHmsosAtomWeight β n Θ₁ Θ₂ H)) =
        ENNReal.ofReal (physicalHmsosAtomPartition β n Θ₁ Θ₂) := by
      change (∑' H : PhysicalHmsosRoot n Θ₁ Θ₂,
          ENNReal.ofReal (Real.exp (-β *
            (physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ)))) =
        ENNReal.ofReal (∑' H : PhysicalHmsosRoot n Θ₁ Θ₂,
          Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ)))
      exact (ENNReal.ofReal_tsum_of_nonneg (fun H => (Real.exp_pos _).le)
        (physicalHmsos_partition_finiteness β hβ n Θ₁ Θ₂).2).symm
    change (∑' H : PhysicalHmsosRoot n Θ₁ Θ₂,
      ENNReal.ofReal (physicalHmsosAtomWeight β n Θ₁ Θ₂ H)).toReal = _
    rw [hZ, ENNReal.toReal_ofReal]
    exact le_of_lt (physicalHmsosAtomPartition_pos β hβ n Θ₁ Θ₂)
  rw [← physicalHmsosLaw_eq_hmsosLaw β n Θ₁ Θ₂]
  change physicalHmsosExpectation β f = ∫ H, F H ∂ physicalHmsosLaw β n Θ₁ Θ₂
  unfold physicalHmsosExpectation physicalHmsosLaw TiltedIsing.gibbsLaw
  rw [MeasureTheory.integral_smul_measure]
  change (∑' H : PhysicalHmsosRoot n Θ₁ Θ₂, w H * f H) /
      physicalHmsosAtomPartition β n Θ₁ Θ₂ =
    ((∑' H : PhysicalHmsosRoot n Θ₁ Θ₂, c H)⁻¹).toReal •
      ∫ x, F x ∂ Measure.sum (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
        c H • Measure.dirac H.1)
  rw [hsumDirac]
  simp only [smul_eq_mul, ENNReal.toReal_inv, hnormalizer, w]
  rw [div_eq_mul_inv]
  ring

/-! ### Statement — Palm observation representative independence

Lean statement, verbatim:

```lean
theorem physicalPalmDiagonalObservation_representative
    {n Θ₁ Θ₂ : ℕ+} {Decoration : Type*}
    (decorate : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → Decoration)
    (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂)
    (hH : Quotient.mk _ H = q) :
    (physicalPalmDiagonalObservation decorate q).1 =
      fun e => decide (e ∈ surfacePlaquetteImage (rootingT1Config H.1))
```

- Orbit representative: `q` and the arbitrary height-class representative `H` are related by `hH`.
- Matching record: the first component of `physicalPalmDiagonalObservation` is the left side; the right side records `H` directly.
- Diagonal translation invariance: `physicalPalm_surfacePlaquetteImage_diagonalTranslate` proves the underlying projected edge-set equality.
- Decoration: `decorate q` is constant on the quotient by its type and is not altered by the matching-coordinate rewrite.
-/

/-! ### Statement — frozen-law expectation rewrite

Lean statement, verbatim:

```lean
theorem physicalHmsosExpectation_eq_hmsosLaw_integral
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ)
    (hf : ∃ B : ℝ, ∀ H, ‖f H‖ ≤ B) :
    physicalHmsosExpectation β f =
      ∫ H, (if hH : H ∈ physicalHmsosRootedHeights n Θ₁ Θ₂
        then f ⟨H, hH⟩ else 0) ∂ TiltedIsing.hmsosLaw β n Θ₁ Θ₂
```

- Inverse temperature and positivity: `(β : ℝ)` and `hβ` are the first two arguments.
- Sector: `{n Θ₁ Θ₂ : ℕ+}` is the implicit sector.
- Observable and boundedness: `f` and `hf` are the final hypotheses.
- Conclusion: the quotient-series expectation equals the integral under the frozen law, extended by zero off the rooted support.
- The proof uses `physicalHmsosLaw_eq_hmsosLaw` after identifying the Bochner integral of the Gibbs sum with the rooted weighted series.
-/

/-! ### Statement — concrete RG sampling regime

Lean statement, verbatim:

```lean
theorem physicalPalmRgFactor_example
    (β : ℝ) (hβ : 0 < β) (hR : 2 ≤ historyRadius β)
    (p : RootingVolumeExactPreimageSum 1200 400 400) :
    physicalHmsosSectorMass β p.1 =
        (canonicalCompletion physicalPalmRgExampleSlopes
          physicalPalmRgExampleSlopes_compactPositive β hR p.1.1).toReal /
          (∑' M : RootingVolumeTorusTiling 1200 400 400,
            (canonicalCompletion physicalPalmRgExampleSlopes
              physicalPalmRgExampleSlopes_compactPositive β hR M.1).toReal) ∧
      physicalHmsosCompleteFiberMass β p =
        physicalHmsosHeightClassWeight β 1200 400 400 p.2.1 /
          (canonicalCompletion physicalPalmRgExampleSlopes
            physicalPalmRgExampleSlopes_compactPositive β hR p.1.1).toReal
```

- Temperature and RG radius: `β`, `hβ`, and `hR` appear in the leading hypotheses.
- Regime: `p` is an exact preimage at period `1200` and windings `(400,400)`, so both slopes are `1/3`.
- Conclusion: the sector probability and complete-fiber probability are the two conjuncts.
- The compact positive slope set `{(1/3,1/3)}` is proved in `physicalPalmRgExampleSlopes_compactPositive`.
-/

end TiltedIsing.Impl.Transfer

end
