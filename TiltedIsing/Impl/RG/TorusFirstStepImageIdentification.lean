-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepWindingComparison
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumePeriodization
import TiltedIsing.Impl.RG.InfraredTorusTwistedFourier
import Mathlib.Tactic

/-! # Common images for the actual initial cumulants

The signed expansions and common image index come from
`thm:torus-first-step#bulk-limit` (the proof of Theorem 5.15 [`thm:torus-first-step`]). Their absolute mass comes
from `thm:torus-first-step#torus-node-bounds` (the proof of Theorem 5.15 [`thm:torus-first-step`]), with the
reserved spatial and initial pattern-size weights in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`].

The comparison is made "in a local gauge removing the twist" (Theorem 5.15 [`thm:torus-first-step`]).
The raw rows `torusFirstStepImageTorusRow` and `torusFirstStepImageBulkRow`
are kept as coefficient extractions. The comparison contract
`TorusFirstStepCommonBBFImageIdentification` uses the gauged torus row
`torusFirstStepImageGaugedTorusRow` and the physical bulk row
`torusFirstStepImagePhysicalBulkRow`, which use one output-colour convention.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- An ordered physical row starts at the origin and keeps a colour
at every occurrence, including the pinned one. -/
abbrev TorusFirstStepImageRow (Γ : AddSubgroup (ℤ × ℤ)) (n : ℕ) :=
  (Fin (n + 2) → Bool) × (Fin (n + 1) → (ℤ × ℤ) ⧸ Γ)

/-- Exterior basis index of one position and colour. -/
@[expose] noncomputable def torusFirstStepImageSiteIndex (T : RGTorusShape)
    (x : HexCoord ⧸ rgPeriodLattice T.basis) (black : Bool) :
    Fin (2 * torusFirstStepSiteCount T) :=
  let i := (rgBerezinCoordinateIndex T).symm x
  have hi : i.val < torusFirstStepSiteCount T := i.isLt
  if black then ⟨i.val, by omega⟩
  else ⟨torusFirstStepSiteCount T + i.val, by omega⟩

/-- Raw coefficient of the signed connected site series in the ordered
physical row. The exterior monomial coordinate supplies the ordering
sign and vanishes for a repeated generator. The twist phase uses the
coset representative of every leg, including the root.
The comparison contract uses `torusFirstStepImageGaugedTorusRow`. -/
@[expose] noncomputable def torusFirstStepImageTorusRow
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T)) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) : ℂ :=
  let x := Fin.cons 0 q.2
  let v := fun i => torusFirstStepImageSiteIndex T (x i) (q.1 i)
  let U := Finset.univ.image v
  let B := monomialBasis (torusFirstStepSiteCount T)
  let sign := B.coord U (ExteriorAlgebra.ιMulti ℂ (n + 2)
    (fun i => Pi.single (v i) 1))
  let gauge := ∏ i, torusFirstStepLocalGauge y
    (infraredTorusImageEquiv (rgPeriodLattice T.basis) (x i, 0), q.1 i)
  gauge * sign * ∑' r, B.coord U (terms r)

/-- Raw evaluation of a signed bulk kernel by external twisted
periodization. The occurrence of an output uses the input-pattern map
`firstTreePlanarOccurrence` at the row colour.
The comparison contract uses `torusFirstStepImagePhysicalBulkRow`. -/
@[expose] noncomputable def torusFirstStepImageBulkRow [LinearOrder FieldOccurrence]
    (Γ : AddSubgroup (ℤ × ℤ)) (K : Finset FieldOccurrence → ℂ) (n : ℕ)
    (τ : (Fin (n + 2) → Bool) → Fin (n + 1) → AddChar Γ ℂ)
    (q : TorusFirstStepImageRow Γ n) : ℂ :=
  finiteVolumeRelativePeriodization Γ (τ q.1) (fun (x : Fin (n + 1) → ℤ × ℤ) =>
    let x' : Fin (n + 2) → ℤ × ℤ := Fin.cons 0 x
    initialEndpoint_orderedSupport K (fun i => firstTreePlanarOccurrence (x' i, q.1 i))) q.2

/-! ### The local gauge and the output-colour convention -/

/-- The fixed sign of a physical output field in the planar external-field
convention: `-1` on a black output and `1` on a white output. It is
`torusFirstTreesPlanarOutputSign` written on colours. -/
@[expose] def torusFirstStepImageColourSign (black : Bool) : ℂ :=
  if black then -1 else 1

/-- The lift of an ordered row used by the local gauge: the pinned root
at the origin, and every other leg at the coset representative used by
`finiteVolumeRelativePeriodization`. -/
@[expose] noncomputable def torusFirstStepImageLift (Γ : AddSubgroup (ℤ × ℤ)) (n : ℕ)
    (q : TorusFirstStepImageRow Γ n) : Fin (n + 2) → ℤ × ℤ :=
  Fin.cons 0 (fun i => infraredTorusImageEquiv Γ (q.2 i, 0))

/-- The vertex phase at one lifted physical output: the fixed colour sign
and the twist gauge. -/
@[expose] noncomputable def torusFirstStepImageVertexPhase (y : Fin 3 → ℂ)
    (v : HexVertex) : ℂ :=
  torusFirstStepImageColourSign v.2 * torusFirstStepLocalGauge y v

/-- The ordered signed coefficient of a torus series, multiplied by the
vertex phases of a chosen lift of its legs. -/
@[expose] noncomputable def torusFirstStepImageGaugedCoefficient
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T)) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (lift : Fin (n + 2) → HexCoord) : ℂ :=
  let x := Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2
  let v := fun i => torusFirstStepImageSiteIndex T (x i) (q.1 i)
  let U := Finset.univ.image v
  let B := monomialBasis (torusFirstStepSiteCount T)
  let sign := B.coord U (ExteriorAlgebra.ιMulti ℂ (n + 2)
    (fun i => Pi.single (v i) 1))
  (∏ i, torusFirstStepImageVertexPhase y (lift i, q.1 i)) * sign *
    ∑' r, B.coord U (terms r)

/-- The torus row in the local gauge removing the twist (Theorem 5.15 [`thm:torus-first-step`]):
the vertex phases are taken at `torusFirstStepImageLift`, with the root
at the origin. -/
@[expose] noncomputable def torusFirstStepImageGaugedTorusRow
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T)) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) : ℂ :=
  torusFirstStepImageGaugedCoefficient T y terms n q
    (torusFirstStepImageLift (rgPeriodLattice T.basis) n q)

/-- The planar occurrence of a physical output vertex. The bulk kernel
labels an output by the colour of the input field to which its external
leg attaches, which is the opposite physical colour
(`torusFirstStep_bulkWindowOutput_eq_outputOccurrence`). -/
@[expose] def torusFirstStepImageOutputOccurrence (v : HexVertex) : FieldOccurrence :=
  firstTreePlanarOccurrence (v.1, !v.2)

/-- The boundary character of an output leg. It is the inverse of the
change of the local gauge under a period of the leg, so it removes the
dependence of the gauged coefficient on the lift
(`torusFirstStepImageGaugedCoefficient_add_period`). -/
@[expose] noncomputable def torusFirstStepImageBoundaryCharacter (T : RGTorusShape)
    (y : Fin 3 → ℂ) (black : Bool) : AddChar (rgPeriodLattice T.basis) ℂ :=
  let χ := (torusFirstStepOrientationCharacter y).compAddMonoidHom
    (torusFirstStepModeCoordinates.toAddMonoidHom.comp (rgPeriodLattice T.basis).subtype)
  if black then χ⁻¹ else χ

/-- The boundary characters of the nonroot legs of an ordered row. -/
@[expose] noncomputable def torusFirstStepImageTwist (T : RGTorusShape) (y : Fin 3 → ℂ)
    (n : ℕ) (colour : Fin (n + 2) → Bool) :
    Fin (n + 1) → AddChar (rgPeriodLattice T.basis) ℂ :=
  fun i => torusFirstStepImageBoundaryCharacter T y (colour i.succ)

/-- The bulk kernel evaluated at the physical outputs of an ordered row and
periodized with the boundary characters of the local gauge. -/
@[expose] noncomputable def torusFirstStepImagePhysicalBulkRow [LinearOrder FieldOccurrence]
    (T : RGTorusShape) (y : Fin 3 → ℂ) (K : Finset FieldOccurrence → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) : ℂ :=
  finiteVolumeRelativePeriodization (rgPeriodLattice T.basis)
    (torusFirstStepImageTwist T y n q.1) (fun (x : Fin (n + 1) → ℤ × ℤ) =>
      let x' : Fin (n + 2) → ℤ × ℤ := Fin.cons 0 x
      initialEndpoint_orderedSupport K
        (fun i => torusFirstStepImageOutputOccurrence (x' i, q.1 i))) q.2

/-- Reverse every colour of an ordered row. -/
@[expose] def torusFirstStepImageColourFlip {Γ : AddSubgroup (ℤ × ℤ)} {n : ℕ}
    (q : TorusFirstStepImageRow Γ n) : TorusFirstStepImageRow Γ n :=
  (fun i => !q.1 i, q.2)

/-- The physical bulk row is the raw bulk row of the colour-reversed row,
with the boundary characters of the original colours. -/
theorem torusFirstStepImagePhysicalBulkRow_eq_bulkRow_flip [LinearOrder FieldOccurrence]
    (T : RGTorusShape) (y : Fin 3 → ℂ) (K : Finset FieldOccurrence → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
    torusFirstStepImagePhysicalBulkRow T y K n q =
      torusFirstStepImageBulkRow (rgPeriodLattice T.basis) K n
        (fun _ => torusFirstStepImageTwist T y n q.1) (torusFirstStepImageColourFlip q) :=
  rfl

/-- The local gauge never vanishes. -/
theorem torusFirstStepLocalGauge_ne_zero (y : Fin 3 → ℂ) (v : HexVertex) :
    torusFirstStepLocalGauge y v ≠ 0 := by
  have ht (x : HexCoord) : torusFirstStepOrientationCharacter y x ≠ 0 := by
    intro h
    have := torusFirstStepOrientationCharacter_norm y x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hm : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  unfold torusFirstStepLocalGauge
  split_ifs
  · exact mul_ne_zero hm (ht _)
  · exact inv_ne_zero (ht _)

/-- A period added to a lifted leg changes its twist gauge by the inverse
of the boundary character of its colour. -/
theorem torusFirstStepLocalGauge_add_period (T : RGTorusShape) (y : Fin 3 → ℂ)
    (x : HexCoord) (b : Bool) (γ : rgPeriodLattice T.basis) :
    torusFirstStepLocalGauge y (x + γ.val, b) *
      torusFirstStepImageBoundaryCharacter T y b γ = torusFirstStepLocalGauge y (x, b) := by
  let t := torusFirstStepOrientationCharacter y
  let R := torusFirstStepModeCoordinates
  have hR : R (x + γ.val) = R x + R γ.val := map_add R x γ.val
  have hγ : t (R γ.val) ≠ 0 := by
    intro h
    have := torusFirstStepOrientationCharacter_norm y (R γ.val)
    rw [show torusFirstStepOrientationCharacter y (R γ.val) = 0 from h, norm_zero] at this
    exact zero_ne_one this
  cases b
  · change (t (R (x + γ.val)))⁻¹ * t (R γ.val) = (t (R x))⁻¹
    rw [hR, AddChar.map_add_eq_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hγ, mul_one]
  · change (torusFirstStepModeGauge y * t (R (x + γ.val))) * (t (R (-γ.val))) =
      torusFirstStepModeGauge y * t (R x)
    rw [hR, map_neg R, AddChar.map_add_eq_mul, mul_assoc, mul_assoc,
      ← AddChar.map_add_eq_mul t (R γ.val), add_neg_cancel, AddChar.map_zero_eq_one, mul_one]

/-- The boundary characters are exactly those which remove the choice of
lift: moving every nonroot leg by a period multiplies the gauged
coefficient by the inverse of the product of their characters. -/
theorem torusFirstStepImageGaugedCoefficient_add_period
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T)) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (γ : Fin (n + 1) → rgPeriodLattice T.basis) :
    let Γ := rgPeriodLattice T.basis
    torusFirstStepImageGaugedCoefficient T y terms n q
        (Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ))) *
      (∏ i, torusFirstStepImageTwist T y n q.1 i (γ i)) =
      torusFirstStepImageGaugedTorusRow T y terms n q := by
  intro Γ
  unfold torusFirstStepImageGaugedTorusRow torusFirstStepImageGaugedCoefficient
  dsimp only
  have hlift (i : Fin (n + 1)) :
      finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ) i =
        infraredTorusImageEquiv Γ (q.2 i, 0) + (γ i).val :=
    infraredTorusImageEquiv_add Γ (q.2 i) (γ i)
  simp only [Fin.prod_univ_succ (n := n + 1), Fin.cons_zero, Fin.cons_succ,
    torusFirstStepImageLift, hlift]
  have hprod : (∏ i : Fin (n + 1), torusFirstStepImageVertexPhase y
      (infraredTorusImageEquiv Γ (q.2 i, 0) + (γ i).val, q.1 i.succ)) *
      (∏ i, torusFirstStepImageTwist T y n q.1 i (γ i)) =
      ∏ i : Fin (n + 1), torusFirstStepImageVertexPhase y
        (infraredTorusImageEquiv Γ (q.2 i, 0), q.1 i.succ) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold torusFirstStepImageVertexPhase torusFirstStepImageTwist
    rw [mul_assoc, torusFirstStepLocalGauge_add_period]
  rw [← hprod]
  ring

/-- The gauged torus row is the raw row multiplied by the colour signs and
by the change of the root gauge from the coset representative of the
origin to the origin itself. -/
theorem torusFirstStepImageGaugedTorusRow_eq
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T)) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
    torusFirstStepImageGaugedTorusRow T y terms n q =
      ((∏ i, torusFirstStepImageColourSign (q.1 i)) *
        (torusFirstStepLocalGauge y (0, q.1 0) *
          (torusFirstStepLocalGauge y
            (infraredTorusImageEquiv (rgPeriodLattice T.basis) (0, 0), q.1 0))⁻¹)) *
      torusFirstStepImageTorusRow T y terms n q := by
  have hne := torusFirstStepLocalGauge_ne_zero y
    (infraredTorusImageEquiv (rgPeriodLattice T.basis) (0, 0), q.1 0)
  unfold torusFirstStepImageGaugedTorusRow torusFirstStepImageGaugedCoefficient
    torusFirstStepImageTorusRow
  dsimp only
  simp only [Fin.prod_univ_succ (n := n + 1), Fin.cons_zero, Fin.cons_succ,
    torusFirstStepImageLift, torusFirstStepImageVertexPhase, Finset.prod_mul_distrib]
  field_simp

/-! ### The comparison contract -/

/-- The single first-step input used by the signed winding comparison,
in the local gauge removing the twist (Theorem 5.15 [`thm:torus-first-step`]).
The regular part keeps the same BBF datum on both sides, including its
sign. The two equations also include their actual exceptional initial
patterns. Each such pattern has size at least `a * N`, and its weighted
mass is charged before the reserve is removed. The budgets sum over
every external degree with the chosen degree and root weights.
The output clauses tie the spatial torus series to the actual normalized
expectation on the slow space. The planar series is the actual bulk
first-step kernel at the same cutoff, evaluated at the physical outputs
with the boundary characters of the gauge. -/
@[expose] noncomputable def TorusFirstStepCommonBBFImageIdentification
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {T : RGTorusShape}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    (I E X : ℕ → Type*)
    (net : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n →
      I n → E n → ℤ × ℤ)
    (regular : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → I n → ℂ)
    (exceptionalTorus exceptionalBulk :
      (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → X n → ℂ)
    (ell : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → I n → ℝ)
    (size : (n : ℕ) → X n → ℝ)
    (weight : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → ℝ)
    (c a N s : ℝ) (Bregular Bexceptional : ℕ → ℝ) (B : ℝ) : Prop :=
  let Γ := rgPeriodLattice T.basis
  let K := initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
    D.profile.toFun D.cutoff.d.val sites
  (∃ scalar V, TorusFirstStepSlowOutputClauses F β ξ hT D.cutoff y 0 terms scalar V) ∧
  (∀ n q, torusFirstStepImageGaugedTorusRow T y terms n q =
      (∑' i, if ∀ e, (net n q i e : (ℤ × ℤ) ⧸ Γ) = 0 then regular n q i else 0) +
      ∑' x, exceptionalTorus n q x) ∧
  (∀ n q, torusFirstStepImagePhysicalBulkRow T y K n q =
      (∑' i, if ∀ e, net n q i e = 0 then regular n q i else 0) +
      ∑' x, exceptionalBulk n q x) ∧
  (∀ n q, 0 ≤ weight n q ∧
    Summable (fun i => ‖regular n q i‖) ∧
    Summable (fun i => Real.exp (c * ell n q i) * ‖regular n q i‖) ∧
    Summable (fun x => Real.exp (c * size n x) *
      (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖))) ∧
  (∀ n q i, (∀ e, (net n q i e : (ℤ × ℤ) ⧸ Γ) = 0) →
    (∃ e, net n q i e ≠ 0) → Real.sqrt (N * s) ≤ ell n q i) ∧
  (∀ n x, a * N ≤ size n x) ∧
  (∀ n, (∑ q, weight n q * ∑' i, Real.exp (c * ell n q i) * ‖regular n q i‖)
    ≤ Bregular n) ∧
  (∀ n, (∑ q, weight n q * ∑' x, Real.exp (c * size n x) *
      (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖)) ≤ Bexceptional n) ∧
  Summable Bregular ∧ Summable Bexceptional ∧
  ((∑' n, Bregular n) + ∑' n, Bexceptional n) ≤ B

/-- The winding estimate for any two families of rows given by a common
regular decomposition with closing constraints modulo `Γ` and on the plane,
and by separately charged exceptional families. -/
theorem torusFirstStep_winding_of_rowDecomposition
    {Γ : AddSubgroup (ℤ × ℤ)} {Row : ℕ → Type*} [∀ n, Fintype (Row n)]
    (A P : (n : ℕ) → Row n → ℂ)
    {I E X : ℕ → Type*}
    (net : (n : ℕ) → Row n → I n → E n → ℤ × ℤ)
    (regular : (n : ℕ) → Row n → I n → ℂ)
    (exceptionalTorus exceptionalBulk : (n : ℕ) → Row n → X n → ℂ)
    (ell : (n : ℕ) → Row n → I n → ℝ) (size : (n : ℕ) → X n → ℝ)
    (weight : (n : ℕ) → Row n → ℝ)
    (c a N s : ℝ) (Bregular Bexceptional : ℕ → ℝ) (B : ℝ)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hN : 0 ≤ N)
    (ht : ∀ n q, A n q =
      (∑' i, if ∀ e, (net n q i e : (ℤ × ℤ) ⧸ Γ) = 0 then regular n q i else 0) +
      ∑' x, exceptionalTorus n q x)
    (hb : ∀ n q, P n q =
      (∑' i, if ∀ e, net n q i e = 0 then regular n q i else 0) +
      ∑' x, exceptionalBulk n q x)
    (hs : ∀ n q, 0 ≤ weight n q ∧
      Summable (fun i => ‖regular n q i‖) ∧
      Summable (fun i => Real.exp (c * ell n q i) * ‖regular n q i‖) ∧
      Summable (fun x => Real.exp (c * size n x) *
        (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖)))
    (hlen : ∀ n q i, (∀ e, (net n q i e : (ℤ × ℤ) ⧸ Γ) = 0) →
      (∃ e, net n q i e ≠ 0) → Real.sqrt (N * s) ≤ ell n q i)
    (hsize : ∀ n x, a * N ≤ size n x)
    (hregular : ∀ n, (∑ q, weight n q * ∑' i, Real.exp (c * ell n q i) * ‖regular n q i‖)
      ≤ Bregular n)
    (hexceptional : ∀ n, (∑ q, weight n q * ∑' x, Real.exp (c * size n x) *
      (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖)) ≤ Bexceptional n)
    (hBr : Summable Bregular) (hBx : Summable Bexceptional)
    (hB : ((∑' n, Bregular n) + ∑' n, Bexceptional n) ≤ B) :
    let mark := fun n q i =>
      (∀ e, (net n q i e : (ℤ × ℤ) ⧸ Γ) = 0) ∧ ∃ e, net n q i e ≠ 0
    (∀ n q, A n q = P n q + (∑' i, if mark n q i then regular n q i else 0) +
        ((∑' x, exceptionalTorus n q x) - ∑' x, exceptionalBulk n q x)) ∧
    let bound := B * max (Real.exp (-c * Real.sqrt (N * s))) (Real.exp (-c * (a * N)))
    (∑' n, ∑ q, weight n q *
      ((∑' i, if mark n q i then ‖regular n q i‖ else 0) +
        ∑' x, (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖))) ≤ bound ∧
    (∑' n, ∑ q, weight n q * ‖A n q - P n q‖) ≤ bound := by
  intro mark
  let w := Real.exp (-c * Real.sqrt (N * s))
  let v := Real.exp (-c * (a * N))
  have hreg (n : ℕ) :=
    finiteVolumeWinding_absoluteFamily_le (mark n) (regular n) (weight n) (ell n) c N s hc
      (fun q => (hs n q).1) (fun q i hi => hlen n q i hi.1 hi.2)
      (fun q => (hs n q).2.2.1)
  have hsign (n : ℕ) (q : Row n) :
      A n q = P n q + (∑' i, if mark n q i then regular n q i else 0) +
          ((∑' x, exceptionalTorus n q x) - ∑' x, exceptionalBulk n q x) := by
    rw [ht n q, hb n q, finiteVolumeWinding_split_closing_constraints Γ
      (net n q) (regular n q) (hs n q).2.1]
    abel
  refine ⟨hsign, ?_⟩
  have hX (n : ℕ) :
      (∑ q, weight n q * ∑' x, (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖)) ≤
        v * Bexceptional n := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hexceptional n) (Real.exp_pos _).le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    rw [mul_left_comm v]
    apply mul_le_mul_of_nonneg_left _ (hs n q).1
    rw [← tsum_mul_left]
    have hsum := ((hs n q).2.2.2).mul_left v
    have hpoint (x : X n) :
        (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖) ≤
          v * (Real.exp (c * size n x) *
            (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖)) := by
      rw [← mul_assoc, show v = Real.exp (-c * (a * N)) from rfl, ← Real.exp_add]
      apply le_mul_of_one_le_left (by positivity)
      exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left (hsize n x) hc])
    exact (hsum.of_nonneg_of_le (fun _ => by positivity) hpoint).tsum_le_tsum hpoint hsum
  have hVr (n : ℕ) : 0 ≤ Bregular n := le_trans
      (Finset.sum_nonneg fun q _ => mul_nonneg (hs n q).1 (tsum_nonneg fun _ => by positivity))
      (hregular n)
  have hVx (n : ℕ) : 0 ≤ Bexceptional n := le_trans
      (Finset.sum_nonneg fun q _ => mul_nonneg (hs n q).1 (tsum_nonneg fun _ => by positivity))
      (hexceptional n)
  have hpoint (n : ℕ) : (∑ q, weight n q *
      ((∑' i, if mark n q i then ‖regular n q i‖ else 0) +
        ∑' x, (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖))) ≤
      max w v * (Bregular n + Bexceptional n) := by
    simp only [mul_add, Finset.sum_add_distrib]
    apply add_le_add
    · have hle : _ ≤ max w v * Bregular n :=
        ((hreg n).trans (mul_le_mul_of_nonneg_left (hregular n) (Real.exp_pos _).le)).trans
          (mul_le_mul_of_nonneg_right (le_max_left w v) (hVr n))
      convert hle using 1
      apply Finset.sum_congr rfl
      intro q _
      congr 1
      apply tsum_congr
      intro i
      by_cases hi : mark n q i <;> simp [hi]
    · exact (hX n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hVx n))
  have hsum := (hBr.add hBx).mul_left (max w v)
  have hnonneg (n : ℕ) : 0 ≤ ∑ q, weight n q *
      ((∑' i, if mark n q i then ‖regular n q i‖ else 0) +
        ∑' x, (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖)) := by
    exact Finset.sum_nonneg fun q _ => mul_nonneg (hs n q).1 (add_nonneg
      (tsum_nonneg fun i => by split_ifs <;> positivity) (tsum_nonneg fun _ => by positivity))
  have hdom := hsum.of_nonneg_of_le hnonneg hpoint
  have htot := (hdom.tsum_le_tsum hpoint hsum).trans
    (show (∑' n, max w v * (Bregular n + Bexceptional n)) ≤ B * max w v by
      rw [tsum_mul_left, hBr.tsum_add hBx, mul_comm]
      exact mul_le_mul_of_nonneg_right hB ((Real.exp_pos _).le.trans (le_max_left _ _)))
  refine ⟨htot, ?_⟩
  have hnorm (n : ℕ) : (∑ q, weight n q * ‖A n q - P n q‖) ≤
        ∑ q, weight n q * ((∑' i, if mark n q i then ‖regular n q i‖ else 0) +
          ∑' x, (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖)) := by
    apply Finset.sum_le_sum
    intro q _
    apply mul_le_mul_of_nonneg_left _ (hs n q).1
    have hr := ((hs n q).2.1).of_nonneg_of_le
      (g := fun i => if mark n q i then ‖regular n q i‖ else 0)
      (fun i => by split_ifs <;> positivity) (fun i => by split_ifs <;> simp)
    have hx := ((hs n q).2.2.2).of_nonneg_of_le
      (g := fun x => ‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖)
      (fun _ => by positivity) (fun x => by
        apply le_mul_of_one_le_left (by positivity)
        exact Real.one_le_exp (mul_nonneg hc ((mul_nonneg ha hN).trans (hsize n x))))
    have hxt := hx.of_nonneg_of_le (g := fun x => ‖exceptionalTorus n q x‖)
      (fun _ => by positivity) (fun x => le_add_of_nonneg_right (norm_nonneg _))
    have hxb := hx.of_nonneg_of_le (g := fun x => ‖exceptionalBulk n q x‖)
      (fun _ => by positivity) (fun x => le_add_of_nonneg_left (norm_nonneg _))
    have heq : A n q - P n q =
        (∑' i, if mark n q i then regular n q i else 0) +
          ((∑' x, exceptionalTorus n q x) - ∑' x, exceptionalBulk n q x) := by
      rw [hsign n q]
      ring
    have hr' : Summable (fun i => ‖if mark n q i then regular n q i else 0‖) := by
      simpa only [apply_ite, norm_zero] using hr
    have hrb : ‖∑' i, if mark n q i then regular n q i else 0‖ ≤
        ∑' i, if mark n q i then ‖regular n q i‖ else 0 := by
      simpa only [apply_ite, norm_zero] using norm_tsum_le_tsum_norm hr'
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add hrb
      ((norm_sub_le _ _).trans
        (calc
          _ ≤ (∑' x, ‖exceptionalTorus n q x‖) + (∑' x, ‖exceptionalBulk n q x‖) :=
            add_le_add (norm_tsum_le_tsum_norm hxt) (norm_tsum_le_tsum_norm hxb)
          _ = _ := (hxt.tsum_add hxb).symm)))
  have hp (n : ℕ) : 0 ≤ ∑ q, weight n q * ‖A n q - P n q‖ :=
    Finset.sum_nonneg fun q _ => mul_nonneg (hs n q).1 (norm_nonneg _)
  exact (((hdom.of_nonneg_of_le hp hnorm).tsum_le_tsum hnorm hdom).trans htot)

/-- The complete first-step winding estimate in the local gauge, before
cancellation. The exceptional torus and bulk contributions pay the
reserved size exponent separately. All external degrees use the same
two rates. -/
theorem torusFirstStep_winding_of_commonBBFImageIdentification
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {T : RGTorusShape}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    (I E X : ℕ → Type*)
    (net : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n →
      I n → E n → ℤ × ℤ)
    (regular : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → I n → ℂ)
    (exceptionalTorus exceptionalBulk :
      (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → X n → ℂ)
    (ell : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → I n → ℝ)
    (size : (n : ℕ) → X n → ℝ)
    (weight : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → ℝ)
    (c a N s : ℝ) (Bregular Bexceptional : ℕ → ℝ) (B : ℝ)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hN : 0 ≤ N)
    (h : TorusFirstStepCommonBBFImageIdentification Q hT D L M sites y terms I E X
      net regular exceptionalTorus exceptionalBulk ell size weight c a N s
      Bregular Bexceptional B) :
    let Γ := rgPeriodLattice T.basis
    let K := initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
      D.profile.toFun D.cutoff.d.val sites
    let mark := fun n q i =>
      (∀ e, (net n q i e : (ℤ × ℤ) ⧸ Γ) = 0) ∧ ∃ e, net n q i e ≠ 0
    (∀ n q, torusFirstStepImageGaugedTorusRow T y terms n q =
      torusFirstStepImagePhysicalBulkRow T y K n q +
        (∑' i, if mark n q i then regular n q i else 0) +
        ((∑' x, exceptionalTorus n q x) - ∑' x, exceptionalBulk n q x)) ∧
    let bound := B * max (Real.exp (-c * Real.sqrt (N * s))) (Real.exp (-c * (a * N)))
    (∑' n, ∑ q, weight n q *
      ((∑' i, if mark n q i then ‖regular n q i‖ else 0) +
        ∑' x, (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖))) ≤ bound ∧
    (∑' n, ∑ q, weight n q * ‖torusFirstStepImageGaugedTorusRow T y terms n q -
      torusFirstStepImagePhysicalBulkRow T y K n q‖) ≤ bound := by
  dsimp only [TorusFirstStepCommonBBFImageIdentification] at h
  obtain ⟨_, ht, hb, hs, hlen, hsize, hregular, hexceptional, hBr, hBx, hB⟩ := h
  exact torusFirstStep_winding_of_rowDecomposition (Γ := rgPeriodLattice T.basis)
    (torusFirstStepImageGaugedTorusRow T y terms)
    (torusFirstStepImagePhysicalBulkRow T y (initialEndpoint_bulkSignedKernel Q L M D.cutoff
      (fun _ => 1) D.profile.toFun D.cutoff.d.val sites))
    net regular exceptionalTorus exceptionalBulk ell size weight c a N s
    Bregular Bexceptional B hc ha hN ht hb hs hlen hsize hregular hexceptional hBr hBx hB

end TiltedIsing.Impl.RG

/-!
## Statement

Source: Theorem 5.15 [`thm:torus-first-step`]: "For fixed β, in a local gauge
removing the twist, these kernels converge at each fixed root to the bulk
kernels of `thm:bulk-first-step`, uniformly in the twists." The image
index is that of `#bulk-limit` (the proof of Theorem 5.15 [`thm:torus-first-step`]); the absolute mass is that of
`#torus-node-bounds` (the proof of Theorem 5.15 [`thm:torus-first-step`]) with the reserves of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`].

```lean
@[expose] noncomputable def TorusFirstStepCommonBBFImageIdentification
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    (I E X : ℕ → Type*) (net) (regular) (exceptionalTorus exceptionalBulk)
    (ell) (size) (weight) (c a N s : ℝ) (Bregular Bexceptional : ℕ → ℝ) (B : ℝ) : Prop :=
  (∃ scalar V, TorusFirstStepSlowOutputClauses F β ξ hT D.cutoff y 0 terms scalar V) ∧
  (∀ n q, torusFirstStepImageGaugedTorusRow T y terms n q =
      (∑' i, if ∀ e, (net n q i e : (ℤ × ℤ) ⧸ Γ) = 0 then regular n q i else 0) +
      ∑' x, exceptionalTorus n q x) ∧
  (∀ n q, torusFirstStepImagePhysicalBulkRow T y K n q =
      (∑' i, if ∀ e, net n q i e = 0 then regular n q i else 0) +
      ∑' x, exceptionalBulk n q x) ∧
  -- summability, winding length, size threshold, degree budgets: unchanged
```

 A natural alternative compares
`torusFirstStepImageTorusRow` with `torusFirstStepImageBulkRow Γ K n (τ n)`
for a free family of characters `τ`. The compiled diagnostics in
a module not included in this release show that this encoding cannot hold:
`torusFirstStep_bulkWindowOutput_tag_eq_flipped` (the bulk kernel tags a
physical output of colour `b` by `!b`, while the raw bulk row used `b`),
`torusFirstStep_imageTorusPair_blackSign` (the fixed black-field sign is `-1`
on a black–white row even at the principal image, where every character is
`1`), and `torusFirstStep_actualCommonPiece_rawGauge_separated` (for an
actual fixed piece of odd black degree with planar coefficient `B ≠ 0`, the
comparison without that sign has error `> ‖B‖` for all large tori). A third
point: the raw torus row takes the root gauge at
the coset representative `infraredTorusImageEquiv Γ (0, 0)` of the origin,
which is a choice and need not be `0`, while the bulk row pins the root at `0`;
the two differ by the unit twist phase of that period.

The rows use one convention, the physical colour of the output:
* `torusFirstStepImageGaugedTorusRow` multiplies the ordered coefficient by
  the vertex phase `torusFirstStepImageColourSign b * torusFirstStepLocalGauge y (x̃, b)`
  at the lift `x̃ = torusFirstStepImageLift` (root at `0`, other legs at their
  coset representatives). `torusFirstStepImageGaugedTorusRow_eq` expresses it
  through the raw row.
* `torusFirstStepImagePhysicalBulkRow` evaluates the bulk kernel at
  `torusFirstStepImageOutputOccurrence (x̃, b) = firstTreePlanarOccurrence (x̃, !b)`,
  which is the window output occurrence
  (`torusFirstStep_bulkWindowOutput_eq_outputOccurrence`), and periodizes with
  the boundary characters `torusFirstStepImageTwist`. These are no longer free:
  `torusFirstStepImageGaugedCoefficient_add_period` shows that they are exactly
  the characters which remove the dependence of the gauged coefficient on the
  lift. `torusFirstStepImagePhysicalBulkRow_eq_bulkRow_flip` expresses the row
  through the raw bulk row of the colour-reversed row.
* The other clauses are unchanged. The old statement is not kept: its only
  consumers were `torusFirstStep_winding_of_commonBBFImageIdentification` and
  `torusFirstStep_commonBBFImageIdentification_of_treeRows`, both restated here
  and in `TorusFirstStepImageAssembly.lean`.

* `Q`, `T`, `D` and `y` fix the admitted coefficient input, the actual torus,
  the shared ultraviolet cutoff and the twist.
* The first conjunct is the normalized slow output of Theorem 5.15 [`thm:torus-first-step`] with the
  source switched off. The next two conjuncts identify both actual
  cumulants on the common BBF image index of
  `thm:torus-first-step#bulk-limit` (the proof of Theorem 5.15 [`thm:torus-first-step`]). The respective closing
  constraints are modulo the torus period lattice and on the planar lattice.
* The rate. The statement of `thm:torus-first-step` (Theorem 5.15 [`thm:torus-first-step`]) asserts
  convergence at each fixed root, uniformly in the twists, without a rate. The
  rate `e^{-c √(N s)}` that this contract carries through `ell`, and the rate
  `e^{-c a N}` through `size`, are the first-integration case of
  `lem:finite-size-source-kernels`, the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] ("with factor
  `e^{-c√(Ns_j)}` (and `e^{-c√N}` at the first integration)"; nonplanar initial
  coefficients "of size at least `cN`" pay `e^{-cN}`). By
  `torusFirstStep_commonBBFImageIdentification_of_weightedDifference` and
  `torusFirstStep_winding_of_commonBBFImageIdentification` the contract is
  equivalent to that weighted first-step finite-size estimate.
* `ell` charges the spatial reserve from the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] only to winding
  configurations. `size` charges exceptional inputs of both expansions to
  the initial pattern-size reserve in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`].
* The two series of budgets express the degree-uniform absolute estimate
  before signed summation, from `thm:torus-first-step#torus-node-bounds`
  (the proof of Theorem 5.15 [`thm:torus-first-step`]). When applied to a family of tori the weights and the total
  budget are fixed before torus size and twist.
-/
