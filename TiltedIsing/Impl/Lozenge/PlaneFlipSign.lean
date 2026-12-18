-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.PlaneFlipDescent
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-!
# Finite relative permutations for plane matchings

-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- The black-coordinate permutation comparing two complete plane matchings. -/
@[expose] noncomputable def planeRelativePerm (M N : PlaneHoneycombMatching) :
    Equiv.Perm HexCoord :=
  (planeMatchingEquiv M).trans (planeMatchingEquiv N).symm

@[simp] theorem planeRelativePerm_apply (M N : PlaneHoneycombMatching) (p : HexCoord) :
    planeRelativePerm M N p = (planeMatchingEquiv N).symm (planeMatchingEquiv M p) := rfl

/-- If two matchings agree at a black coordinate, their relative permutation fixes it. -/
theorem planeRelativePerm_apply_eq_self_of_equiv_eq
    (M N : PlaneHoneycombMatching) (p : HexCoord)
    (h : planeMatchingEquiv M p = planeMatchingEquiv N p) :
    planeRelativePerm M N p = p := by
  simp [planeRelativePerm, h]

/-- Restrict a finitely supported permutation to a finite set containing its support. -/
noncomputable def planePermOn (S : Finset HexCoord) (π : Equiv.Perm HexCoord)
    (hfix : ∀ p, p ∉ S → π p = p) : Equiv.Perm {p : HexCoord // p ∈ S} := by
  classical
  have hmap (p : {p : HexCoord // p ∈ S}) : π p.1 ∈ S := by
    by_contra hout
    have hp : π p.1 = p.1 := π.injective (hfix (π p.1) hout)
    have hmem : π p.1 ∈ S := by rw [hp]; exact p.2
    exact hout hmem
  have hinvMap (p : {p : HexCoord // p ∈ S}) : π.symm p.1 ∈ S := by
    by_contra hout
    have hfix' := hfix (π.symm p.1) hout
    have hp : p.1 = π.symm p.1 := by
      calc
        p.1 = π (π.symm p.1) := by simp
        _ = π.symm p.1 := hfix'
    have hmem : π.symm p.1 ∈ S := by rw [← hp]; exact p.2
    exact hout hmem
  refine
    { toFun := fun p => ⟨π p.1, hmap p⟩
      invFun := fun p => ⟨π.symm p.1, hinvMap p⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro p
    apply Subtype.ext
    exact Equiv.symm_apply_apply π p.1
  · intro p
    apply Subtype.ext
    exact Equiv.apply_symm_apply π p.1

/-- Restrict the relative permutation to a finite set containing its support. -/
noncomputable def planeRelativePermOn (S : Finset HexCoord)
    (M N : PlaneHoneycombMatching)
    (hagree : ∀ p, p ∉ S → planeMatchingEquiv M p = planeMatchingEquiv N p) :
    Equiv.Perm {p : HexCoord // p ∈ S} :=
  planePermOn S (planeRelativePerm M N) (by
    intro p hp
    exact planeRelativePerm_apply_eq_self_of_equiv_eq M N p (hagree p hp))

@[simp] theorem planeRelativePermOn_apply_val (S : Finset HexCoord)
    (M N : PlaneHoneycombMatching)
    (hagree : ∀ p, p ∉ S → planeMatchingEquiv M p = planeMatchingEquiv N p)
    (p : {p : HexCoord // p ∈ S}) :
    (planeRelativePermOn S M N hagree p).1 = planeRelativePerm M N p.1 := rfl

@[simp] theorem planeRelativePermOn_symm_apply_val (S : Finset HexCoord)
    (M N : PlaneHoneycombMatching)
    (hagree : ∀ p, p ∉ S → planeMatchingEquiv M p = planeMatchingEquiv N p)
    (p : {p : HexCoord // p ∈ S}) :
    ((planeRelativePermOn S M N hagree).symm p).1 =
      (planeRelativePerm M N).symm p.1 := rfl

@[simp] theorem planePermOn_apply_val (S : Finset HexCoord) (π : Equiv.Perm HexCoord)
    (hfix : ∀ p, p ∉ S → π p = p) (p : {p : HexCoord // p ∈ S}) :
    (planePermOn S π hfix p).1 = π p.1 := rfl

@[simp] theorem planePermOn_symm_apply_val (S : Finset HexCoord) (π : Equiv.Perm HexCoord)
    (hfix : ∀ p, p ∉ S → π p = p) (p : {p : HexCoord // p ∈ S}) :
    ((planePermOn S π hfix).symm p).1 = π.symm p.1 := rfl

/-- Enlarge a finite height-disagreement set to cover the two increments that determine
the matching orientation at each black coordinate. -/
@[expose] def planeHeightSignCarrier (S : Finset HexCoord) : Finset HexCoord :=
  S ∪ (S.image (fun p => p-(1,0)) ∪ S.image (fun p => p-(1,1)))

/-- A constant height difference away from `S` makes the coordinate matching maps agree
away from the finite carrier of the east and diagonal increments. -/
theorem planeMatchingEquiv_eq_of_shiftedHeight_eq_off
    (M N : PlaneHoneycombMatching) (c : ℤ) (S : Finset HexCoord)
    (hheight : ∀ p, p ∉ S → shiftedMatchingHeight M c p = matchingHeight N p)
    (p : HexCoord) (hp : p ∉ planeHeightSignCarrier S) :
    planeMatchingEquiv M p = planeMatchingEquiv N p := by
  classical
  have hpS : p ∉ S := by
    intro h
    exact hp (by simp [planeHeightSignCarrier, h])
  have hpE : p+(1,0) ∉ S := by
    intro h
    have himg : p ∈ S.image (fun q => q-(1,0)) := by
      apply Finset.mem_image.mpr
      refine ⟨p+(1,0), h, ?_⟩
      ext <;> simp
    exact hp (by simp [planeHeightSignCarrier, himg])
  have hpD : p+(1,1) ∉ S := by
    intro h
    have himg : p ∈ S.image (fun q => q-(1,1)) := by
      apply Finset.mem_image.mpr
      refine ⟨p+(1,1), h, ?_⟩
      ext <;> simp
    exact hp (by simp [planeHeightSignCarrier, himg])
  have h0 := hheight p hpS
  have h1 := hheight (p+(1,0)) hpE
  have he : matchingEastStep M p = matchingEastStep N p := by
    change matchingHeight M (p+(1,0)) + c = matchingHeight N (p+(1,0)) at h1
    rw [matchingHeight_east M, matchingHeight_east N] at h1
    change matchingHeight M p + c = matchingHeight N p at h0
    omega
  have h2 := hheight (p+(1,1)) hpD
  have hd : matchingHeight M (p+(1,1)) - matchingHeight M p =
      matchingHeight N (p+(1,1)) - matchingHeight N p := by
    change matchingHeight M (p+(1,1)) + c = matchingHeight N (p+(1,1)) at h2
    rw [matchingHeight_diagonal M, matchingHeight_diagonal N] at h2
    change matchingHeight M p + c = matchingHeight N p at h0
    rw [matchingHeight_diagonal M p, matchingHeight_diagonal N p]
    omega
  have hzero : (M.val (blackVertex p) = 0) ↔ (N.val (blackVertex p) = 0) := by
    constructor
    · intro hm
      by_contra hn
      simp [matchingEastStep, hm, hn] at he
    · intro hn
      by_contra hm
      simp [matchingEastStep, hm, hn] at he
  have htwo : (M.val (blackVertex p) = 2) ↔ (N.val (blackVertex p) = 2) := by
    rw [matchingHeight_diagonal M p, matchingHeight_diagonal N p] at hd
    constructor
    · intro hm
      by_contra hn
      simp [hm, hn] at hd
    · intro hn
      by_contra hm
      simp [hm, hn] at hd
  have horient : M.val (blackVertex p) = N.val (blackVertex p) := by
    apply Fin.ext
    omega
  have hmate : M.mate (blackVertex p) = N.mate (blackVertex p) := by
    change lozengeNeighbor (blackVertex p) (M.val (blackVertex p)) =
      lozengeNeighbor (blackVertex p) (N.val (blackVertex p))
    rw [horient]
  unfold planeMatchingEquiv
  change (M.mate (blackVertex p)).1 = (N.mate (blackVertex p)).1
  rw [hmate]

/-- The finite sign of the relative black-coordinate permutation. -/
noncomputable def planeRelativeSignOn (S : Finset HexCoord)
    (M N : PlaneHoneycombMatching)
    (hagree : ∀ p, p ∉ S → planeMatchingEquiv M p = planeMatchingEquiv N p) : ℤˣ := by
  classical
  exact Equiv.Perm.sign (planeRelativePermOn S M N hagree)

/-- The face 3-cycle transported to black coordinates by a reference matching. -/
noncomputable def planeFaceConjugatePerm (N : PlaneHoneycombMatching) (p : HexCoord) :
    Equiv.Perm HexCoord :=
  ((planeMatchingEquiv N).trans (planeHexagonWhitePerm p)).trans
    (planeMatchingEquiv N).symm

@[simp] theorem planeFaceConjugatePerm_apply (N : PlaneHoneycombMatching)
    (p q : HexCoord) :
    planeFaceConjugatePerm N p q =
      (planeMatchingEquiv N).symm
        (planeHexagonWhitePerm p (planeMatchingEquiv N q)) := rfl

/-- Comparing after an upward flip left-composes the relative permutation with the
face cycle transported by the reference matching. -/
theorem planeRelativePerm_addFlip (M N : PlaneHoneycombMatching) (p : HexCoord)
    (h₀ : M.val (blackVertex p) = 2)
    (h₁ : M.val (blackVertex (p-(1,0))) = 0)
    (h₂ : M.val (blackVertex (p-(1,1))) = 1) :
    planeRelativePerm (planeMatchingAddCubeFlip M p h₀ h₁ h₂) N =
      planeFaceConjugatePerm N p * planeRelativePerm M N := by
  apply Equiv.ext
  intro q
  simp [planeRelativePerm, planeFaceConjugatePerm,
    planeMatchingEquiv_addCubeFlip M p h₀ h₁ h₂]

/-- Comparing after a reverse flip left-composes the relative permutation with the
inverse transported face cycle. -/
theorem planeRelativePerm_removeFlip (M N : PlaneHoneycombMatching) (p : HexCoord)
    (h₀ : M.val (blackVertex p) = 0)
    (h₁ : M.val (blackVertex (p-(1,0))) = 1)
    (h₂ : M.val (blackVertex (p-(1,1))) = 2) :
    planeRelativePerm (planeMatchingRemoveCubeFlip M p h₀ h₁ h₂) N =
      (planeFaceConjugatePerm N p).symm * planeRelativePerm M N := by
  apply Equiv.ext
  intro q
  simp [planeRelativePerm, planeFaceConjugatePerm,
    planeMatchingEquiv_removeCubeFlip M p h₀ h₁ h₂]

theorem planeFaceConjugatePerm_apply_origin (N : PlaneHoneycombMatching)
    (p : HexCoord) :
    planeFaceConjugatePerm N p ((planeMatchingEquiv N).symm p) =
      (planeMatchingEquiv N).symm (p-(0,1)) := by
  simp [planeFaceConjugatePerm, planeHexagonWhitePerm_apply_origin]

theorem planeFaceConjugatePerm_apply_lowerLeft (N : PlaneHoneycombMatching)
    (p : HexCoord) :
    planeFaceConjugatePerm N p ((planeMatchingEquiv N).symm (p-(1,1))) =
      (planeMatchingEquiv N).symm p := by
  simp [planeFaceConjugatePerm, planeHexagonWhitePerm_apply_lowerLeft]

theorem planeFaceConjugatePerm_apply_lowerRight (N : PlaneHoneycombMatching)
    (p : HexCoord) :
    planeFaceConjugatePerm N p ((planeMatchingEquiv N).symm (p-(0,1))) =
      (planeMatchingEquiv N).symm (p-(1,1)) := by
  simp [planeFaceConjugatePerm, planeHexagonWhitePerm_apply_lowerRight]

theorem planeFaceConjugatePerm_apply_of_ne (N : PlaneHoneycombMatching)
    (p q : HexCoord) (h₀ : planeMatchingEquiv N q ≠ p)
    (h₁ : planeMatchingEquiv N q ≠ p-(1,1))
    (h₂ : planeMatchingEquiv N q ≠ p-(0,1)) :
    planeFaceConjugatePerm N p q = q := by
  simp [planeFaceConjugatePerm, planeHexagonWhitePerm_apply_of_ne p
    (planeMatchingEquiv N q) h₀ h₁ h₂]

/-- A face cycle has positive sign on every finite carrier containing its support. -/
theorem planeFaceConjugatePerm_signOn (S : Finset HexCoord)
    (N : PlaneHoneycombMatching) (p : HexCoord)
    (hfix : ∀ q, q ∉ S → planeFaceConjugatePerm N p q = q) :
    Equiv.Perm.sign (planePermOn S (planeFaceConjugatePerm N p) hfix) = 1 := by
  classical
  let m := planeMatchingEquiv N
  let qa := m.symm p
  let qb := m.symm (p-(1,1))
  let qc := m.symm (p-(0,1))
  have hwhite := planeHexagonWhiteCoords_distinct p
  have hqab : qa ≠ qb := by
    intro h
    have h' : p = p-(1,1) := by simpa [qa, qb] using congrArg m h
    exact hwhite.2.1 h'
  have hqac : qa ≠ qc := by
    intro h
    have h' : p = p-(0,1) := by simpa [qa, qc] using congrArg m h
    exact hwhite.1 h'
  have hqbc : qb ≠ qc := by
    intro h
    have h' : p-(1,1) = p-(0,1) := by simpa [qb, qc] using congrArg m h
    exact hwhite.2.2 h'.symm
  have hqaS : qa ∈ S := by
    by_contra hout
    have h := hfix qa hout
    rw [planeFaceConjugatePerm_apply_origin N p] at h
    exact hqac h.symm
  have hqbS : qb ∈ S := by
    by_contra hout
    have h := hfix qb hout
    rw [planeFaceConjugatePerm_apply_lowerLeft N p] at h
    exact hqab h
  have hqcS : qc ∈ S := by
    by_contra hout
    have h := hfix qc hout
    rw [planeFaceConjugatePerm_apply_lowerRight N p] at h
    exact hqbc h
  let a : {q : HexCoord // q ∈ S} := ⟨qa, hqaS⟩
  let b : {q : HexCoord // q ∈ S} := ⟨qb, hqbS⟩
  let c : {q : HexCoord // q ∈ S} := ⟨qc, hqcS⟩
  have hab : a ≠ b := by
    intro h
    apply hqab
    exact congrArg Subtype.val h
  have hac : a ≠ c := by
    intro h
    apply hqac
    exact congrArg Subtype.val h
  have hbc : b ≠ c := by
    intro h
    apply hqbc
    exact congrArg Subtype.val h
  have hcycle : planePermOn S (planeFaceConjugatePerm N p) hfix =
      Equiv.swap a b * Equiv.swap a c := by
    apply Equiv.ext
    intro q
    apply Subtype.ext
    by_cases hqa' : q.1 = qa
    · have hq : q = a := by apply Subtype.ext; exact hqa'
      rw [hq]
      rw [planePermOn_apply_val, planeFaceConjugatePerm_apply_origin]
      change qc = ((Equiv.swap a b * Equiv.swap a c) a).val
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    · by_cases hqb' : q.1 = qb
      · have hq : q = b := by apply Subtype.ext; exact hqb'
        rw [hq]
        rw [planePermOn_apply_val, planeFaceConjugatePerm_apply_lowerLeft]
        change qa = ((Equiv.swap a b * Equiv.swap a c) b).val
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab.symm hbc,
          Equiv.swap_apply_right]
      · by_cases hqc' : q.1 = qc
        · have hq : q = c := by apply Subtype.ext; exact hqc'
          rw [hq]
          rw [planePermOn_apply_val, planeFaceConjugatePerm_apply_lowerRight]
          change qb = ((Equiv.swap a b * Equiv.swap a c) c).val
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
        · have hm₀ : m q.1 ≠ p := by
            intro h
            apply hqa'
            dsimp [qa, m]
            exact m.injective (by simpa [m] using h)
          have hm₁ : m q.1 ≠ p-(1,1) := by
            intro h
            apply hqb'
            dsimp [qb, m]
            exact m.injective (by simpa [m] using h)
          have hm₂ : m q.1 ≠ p-(0,1) := by
            intro h
            apply hqc'
            dsimp [qc, m]
            exact m.injective (by simpa [m] using h)
          have hqaSub : q ≠ a := by
            intro h
            exact hqa' (congrArg Subtype.val h)
          have hqbSub : q ≠ b := by
            intro h
            exact hqb' (congrArg Subtype.val h)
          have hqcSub : q ≠ c := by
            intro h
            exact hqc' (congrArg Subtype.val h)
          rw [planePermOn_apply_val,
            planeFaceConjugatePerm_apply_of_ne N p q.1 hm₀ hm₁ hm₂]
          rw [Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne hqaSub hqcSub]
          exact (congrArg Subtype.val
            (Equiv.swap_apply_of_ne_of_ne hqaSub hqbSub)).symm
  rw [hcycle]
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hac]
  simp

/-- Restriction to a finite carrier respects multiplication of permutations that fix
its complement. -/
theorem planePermOn_mul (S : Finset HexCoord) (π ρ : Equiv.Perm HexCoord)
    (hπ : ∀ p, p ∉ S → π p = p) (hρ : ∀ p, p ∉ S → ρ p = p) :
    planePermOn S (π * ρ) (by
      intro p hp
      simp [Equiv.Perm.mul_apply, hπ p hp, hρ p hp]) =
      planePermOn S π hπ * planePermOn S ρ hρ := by
  classical
  apply Equiv.ext
  intro p
  apply Subtype.ext
  simp [Equiv.Perm.mul_apply]

/-- Restricting the inverse of a supported permutation gives the inverse restriction. -/
theorem planePermOn_inv (S : Finset HexCoord) (π : Equiv.Perm HexCoord)
    (hπ : ∀ p, p ∉ S → π p = p) :
    planePermOn S π.symm (by
      intro p hp
      have h := hπ p hp
      simpa using (congrArg π.symm h).symm) = (planePermOn S π hπ).symm := by
  classical
  apply Equiv.ext
  intro p
  apply Subtype.ext
  simp

/-- Adding fixed points to a finite carrier does not change the sign of a supported
permutation. -/
theorem planePermOn_sign_eq_of_subset (A B : Finset HexCoord)
    (π : Equiv.Perm HexCoord) (hAB : A ⊆ B)
    (hfix : ∀ p, p ∉ A → π p = p) :
    Equiv.Perm.sign (planePermOn B π (by
      intro p hp
      exact hfix p (fun hpA => hp (hAB hpA)))) =
      Equiv.Perm.sign (planePermOn A π hfix) := by
  classical
  let e : {p : HexCoord // p ∈ A} ↪ {p : HexCoord // p ∈ B} :=
    ⟨fun p => ⟨p.1, hAB p.2⟩, fun _ _ h => Subtype.ext (by
      simpa using congrArg Subtype.val h)⟩
  have heq : planePermOn B π (by
      intro p hp
      exact hfix p (fun hpA => hp (hAB hpA))) =
      (planePermOn A π hfix).viaFintypeEmbedding e := by
    apply Equiv.ext
    intro q
    by_cases hqA : q.1 ∈ A
    · let a : {p : HexCoord // p ∈ A} := ⟨q.1, hqA⟩
      have he : e a = q := by apply Subtype.ext; rfl
      rw [← he, Equiv.Perm.viaFintypeEmbedding_apply_image]
      apply Subtype.ext
      change π (e a).1 = (planePermOn A π hfix a).1
      rw [planePermOn_apply_val]
      rfl
    · have he : q ∉ Set.range e := by
        rintro ⟨a, ha⟩
        apply hqA
        have hval := congrArg Subtype.val ha
        simpa [e] using hval ▸ a.2
      rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ he]
      apply Subtype.ext
      simp [planePermOn_apply_val, hfix q.1 hqA]
  rw [heq]
  simp

/-- An upward face flip preserves the finite relative sign. The support hypotheses on
both relative permutations are isolated so callers can supply any common finite carrier. -/
theorem planeRelativeSignOn_addFlip_eq (S : Finset HexCoord)
    (M M' N : PlaneHoneycombMatching) (p : HexCoord)
    (hM : ∀ q, q ∉ S → planeMatchingEquiv M q = planeMatchingEquiv N q)
    (hM' : ∀ q, q ∉ S → planeMatchingEquiv M' q = planeMatchingEquiv N q)
    (hflip : planeRelativePerm M' N =
      planeFaceConjugatePerm N p * planeRelativePerm M N) :
    planeRelativeSignOn S M' N hM' = planeRelativeSignOn S M N hM := by
  classical
  let α := planeFaceConjugatePerm N p
  have hπ : ∀ q, q ∉ S → planeRelativePerm M N q = q := by
    intro q hq
    exact planeRelativePerm_apply_eq_self_of_equiv_eq M N q (hM q hq)
  have hπ' : ∀ q, q ∉ S → planeRelativePerm M' N q = q := by
    intro q hq
    exact planeRelativePerm_apply_eq_self_of_equiv_eq M' N q (hM' q hq)
  have hα : ∀ q, q ∉ S → α q = q := by
    intro q hq
    have h := congrArg (fun f : Equiv.Perm HexCoord => f q) hflip
    simpa [α, hπ q hq, hπ' q hq, Equiv.Perm.mul_apply] using h.symm
  have hrestrict : planeRelativePermOn S M' N hM' =
      planePermOn S α hα * planeRelativePermOn S M N hM := by
    apply Equiv.ext
    intro q
    apply Subtype.ext
    change planeRelativePerm M' N q.1 =
      (planePermOn S α hα (planeRelativePermOn S M N hM q)).1
    rw [hflip]
    simp [α, Equiv.Perm.mul_apply]
  unfold planeRelativeSignOn
  rw [hrestrict, Equiv.Perm.sign_mul]
  have hsignα : Equiv.Perm.sign (planePermOn S α hα) = 1 := by
    simpa [α] using planeFaceConjugatePerm_signOn S N p hα
  rw [hsignα]
  simp

/-- A reverse face flip preserves the finite relative sign. -/
theorem planeRelativeSignOn_removeFlip_eq (S : Finset HexCoord)
    (M M' N : PlaneHoneycombMatching) (p : HexCoord)
    (hM : ∀ q, q ∉ S → planeMatchingEquiv M q = planeMatchingEquiv N q)
    (hM' : ∀ q, q ∉ S → planeMatchingEquiv M' q = planeMatchingEquiv N q)
    (hflip : planeRelativePerm M' N =
      (planeFaceConjugatePerm N p).symm * planeRelativePerm M N) :
    planeRelativeSignOn S M' N hM' = planeRelativeSignOn S M N hM := by
  classical
  let α := planeFaceConjugatePerm N p
  have hπ : ∀ q, q ∉ S → planeRelativePerm M N q = q := by
    intro q hq
    exact planeRelativePerm_apply_eq_self_of_equiv_eq M N q (hM q hq)
  have hπ' : ∀ q, q ∉ S → planeRelativePerm M' N q = q := by
    intro q hq
    exact planeRelativePerm_apply_eq_self_of_equiv_eq M' N q (hM' q hq)
  have hα : ∀ q, q ∉ S → α.symm q = q := by
    intro q hq
    have h := congrArg (fun f : Equiv.Perm HexCoord => f q) hflip
    simpa [α, hπ q hq, hπ' q hq, Equiv.Perm.mul_apply] using h.symm
  have hαorig : ∀ q, q ∉ S → α q = q := by
    intro q hq
    have h := congrArg α (hα q hq)
    simpa [α] using h.symm
  have hrestrict : planeRelativePermOn S M' N hM' =
      planePermOn S α.symm hα * planeRelativePermOn S M N hM := by
    apply Equiv.ext
    intro q
    apply Subtype.ext
    change planeRelativePerm M' N q.1 =
      (planePermOn S α.symm hα (planeRelativePermOn S M N hM q)).1
    rw [hflip]
    simp [α, Equiv.Perm.mul_apply]
  have hsign : Equiv.Perm.sign (planePermOn S α.symm hα) = 1 := by
    calc
      Equiv.Perm.sign (planePermOn S α.symm hα) =
          Equiv.Perm.sign (planePermOn S α hαorig).symm := by
        rw [planePermOn_inv S α hαorig]
      _ = Equiv.Perm.sign (planePermOn S α hαorig) := Equiv.Perm.sign_inv _
      _ = 1 := by simpa [α] using planeFaceConjugatePerm_signOn S N p hαorig
  unfold planeRelativeSignOn
  rw [hrestrict, Equiv.Perm.sign_mul, hsign]
  simp

/-- A legal reverse flip changes aligned height at one site, so it preserves any finite
carrier already containing the height disagreement. -/
theorem planeHeightSupport_removeFlip (M N : PlaneHoneycombMatching) (c : ℤ)
    (S : Finset HexCoord) (p : HexCoord)
    (h₀ : M.val (blackVertex p) = 0)
    (h₁ : M.val (blackVertex (p-(1,0))) = 1)
    (h₂ : M.val (blackVertex (p-(1,1))) = 2)
    (hp : p ∈ S)
    (hsupport : ∀ q, shiftedMatchingHeight M c q ≠ matchingHeight N q → q ∈ S) :
    ∀ q, shiftedMatchingHeight
      (planeMatchingRemoveCubeFlip M p h₀ h₁ h₂)
      (c - planeCubeHeightIndicator p (0,0)) q ≠ matchingHeight N q → q ∈ S := by
  intro q hne
  by_contra hout
  have hold : shiftedMatchingHeight M c q = matchingHeight N q := by
    by_contra h
    exact hout (hsupport q h)
  have hqp : q ≠ p := by
    intro h
    subst q
    exact hout hp
  have hu : shiftedMatchingHeight
      (planeMatchingRemoveCubeFlip M p h₀ h₁ h₂)
      (c - planeCubeHeightIndicator p (0,0)) q = shiftedMatchingHeight M c q := by
    rw [planeMatchingRemoveCubeFlip_shiftedHeight]
    simp [planeCubeHeightIndicator, hqp]
  exact hne (hu.trans hold)

/-- A legal upward flip changes aligned height at one site, so it preserves any finite
carrier already containing the height disagreement. -/
theorem planeHeightSupport_addFlip (M N : PlaneHoneycombMatching) (c : ℤ)
    (S : Finset HexCoord) (p : HexCoord)
    (h₀ : M.val (blackVertex p) = 2)
    (h₁ : M.val (blackVertex (p-(1,0))) = 0)
    (h₂ : M.val (blackVertex (p-(1,1))) = 1)
    (hp : p ∈ S)
    (hsupport : ∀ q, shiftedMatchingHeight M c q ≠ matchingHeight N q → q ∈ S) :
    ∀ q, shiftedMatchingHeight
      (planeMatchingAddCubeFlip M p h₀ h₁ h₂)
      (c + planeCubeHeightIndicator p (0,0)) q ≠ matchingHeight N q → q ∈ S := by
  intro q hne
  by_contra hout
  have hold : shiftedMatchingHeight M c q = matchingHeight N q := by
    by_contra h
    exact hout (hsupport q h)
  have hqp : q ≠ p := by
    intro h
    subst q
    exact hout hp
  have hu : shiftedMatchingHeight
      (planeMatchingAddCubeFlip M p h₀ h₁ h₂)
      (c + planeCubeHeightIndicator p (0,0)) q = shiftedMatchingHeight M c q := by
    rw [planeMatchingAddCubeFlip_shiftedHeight]
    simp [planeCubeHeightIndicator, hqp]
  exact hne (hu.trans hold)

/-- Zero finite height distance forces equality on its carrier. -/
theorem planeHeightDistanceOn_eq_zero_forall_eq (S : Finset HexCoord)
    (H K : HexCoord → ℤ)
    (h : planeHeightDistanceOn S H K = 0) :
    ∀ p ∈ S, H p = K p := by
  intro p hp
  unfold planeHeightDistanceOn at h
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun q hq => Nat.zero_le (Int.natAbs (H q - K q)))).mp h p hp
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hterm)

/-- Induction on finite aligned-height distance proves positive relative sign for
complete plane matchings with finitely supported height difference. -/
theorem planeRelativeSignOn_eq_one_of_heightSupport_aux
    (S : Finset HexCoord) (N : PlaneHoneycombMatching) :
    ∀ d (M : PlaneHoneycombMatching) (c : ℤ),
      (hd : planeHeightDistanceOn S (shiftedMatchingHeight M c) (matchingHeight N) = d) →
      (hsupport : ∀ q, shiftedMatchingHeight M c q ≠ matchingHeight N q → q ∈ S) →
      planeRelativeSignOn (planeHeightSignCarrier S) M N
        (fun q hq => planeMatchingEquiv_eq_of_shiftedHeight_eq_off
          M N c S (by
            intro r hr
            by_contra hne
            exact hr (hsupport r hne)) q hq) = 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro M c hd hsupport
    let T := planeHeightSignCarrier S
    let hagree : ∀ q, q ∉ T → planeMatchingEquiv M q = planeMatchingEquiv N q :=
      fun q hq => planeMatchingEquiv_eq_of_shiftedHeight_eq_off M N c S
        (by
          intro r hr
          by_contra hne
          exact hr (hsupport r hne)) q hq
    by_cases hdzero : d = 0
    · have hdistzero : planeHeightDistanceOn S
          (shiftedMatchingHeight M c) (matchingHeight N) = 0 := by
        simpa [hdzero] using hd
      have hall (q : HexCoord) :
          shiftedMatchingHeight M c q = matchingHeight N q := by
        by_cases hq : q ∈ S
        · exact planeHeightDistanceOn_eq_zero_forall_eq S
            (shiftedMatchingHeight M c) (matchingHeight N) hdistzero q hq
        · by_contra hne
          exact hq (hsupport q hne)
      have hc : c = 0 := by
        simpa [shiftedMatchingHeight] using hall 0
      have hheight (q : HexCoord) : matchingHeight M q = matchingHeight N q := by
        have h := hall q
        simpa [shiftedMatchingHeight, hc] using h
      have hMNeq : M = N := by
        apply planeMatching_ext_of_height_steps M N
        · intro q
          have h0 := hheight q
          have h1 := hheight (q+(1,0))
          rw [matchingHeight_east M, matchingHeight_east N] at h1
          omega
        · intro q
          calc
            matchingHeight M (q+(1,1)) - matchingHeight M q =
                matchingHeight N (q+(1,1)) - matchingHeight M q := by rw [hheight]
            _ = matchingHeight N (q+(1,1)) - matchingHeight N q := by rw [hheight]
      have hsign : planeRelativeSignOn T M N hagree = 1 := by
        unfold planeRelativeSignOn
        have hid : planeRelativePermOn T M N hagree = Equiv.refl _ := by
          apply Equiv.ext
          intro q
          apply Subtype.ext
          simp [planeRelativePerm, hMNeq]
        rw [hid]
        simp
      simpa [T] using hsign
    · have hDne : planeHeightDistanceOn S
          (shiftedMatchingHeight M c) (matchingHeight N) ≠ 0 := by
        intro hz
        exact hdzero (hd.symm.trans hz)
      rcases planeMatching_exists_distanceReducingFlip M N c S hsupport hDne with hrem | hadd
      · rcases hrem with ⟨p, h₀, h₁, h₂, hpos, hdist, hfinite⟩
        have hpS : p ∈ S := hsupport p (by omega)
        let M' := planeMatchingRemoveCubeFlip M p h₀ h₁ h₂
        let c' := c - planeCubeHeightIndicator p (0,0)
        have hsupport' := planeHeightSupport_removeFlip M N c S p h₀ h₁ h₂ hpS hsupport
        let hagree' : ∀ q, q ∉ T → planeMatchingEquiv M' q = planeMatchingEquiv N q :=
          fun q hq => planeMatchingEquiv_eq_of_shiftedHeight_eq_off M' N c' S
            (by
              intro r hr
              by_contra hne
              exact hr (hsupport' r hne)) q hq
        have hlt : planeHeightDistanceOn S
            (shiftedMatchingHeight M' c') (matchingHeight N) < d := by
          have hdist' : planeHeightDistanceOn S (shiftedMatchingHeight M' c')
              (matchingHeight N) + 1 =
              planeHeightDistanceOn S (shiftedMatchingHeight M c) (matchingHeight N) := by
            simpa [M', c'] using hdist
          omega
        have hnext := ih _ hlt M' c' rfl hsupport'
        have hflip := planeRelativePerm_removeFlip M N p h₀ h₁ h₂
        have hsigneq := planeRelativeSignOn_removeFlip_eq T M M' N p hagree hagree' hflip
        calc
          planeRelativeSignOn T M N hagree = planeRelativeSignOn T M' N hagree' := hsigneq.symm
          _ = 1 := by simpa [T, M', c', hagree'] using hnext
      · rcases hadd with ⟨p, h₀, h₁, h₂, hneg, hdist, hfinite⟩
        have hpS : p ∈ S := hsupport p (by omega)
        let M' := planeMatchingAddCubeFlip M p h₀ h₁ h₂
        let c' := c + planeCubeHeightIndicator p (0,0)
        have hsupport' := planeHeightSupport_addFlip M N c S p h₀ h₁ h₂ hpS hsupport
        let hagree' : ∀ q, q ∉ T → planeMatchingEquiv M' q = planeMatchingEquiv N q :=
          fun q hq => planeMatchingEquiv_eq_of_shiftedHeight_eq_off M' N c' S
            (by
              intro r hr
              by_contra hne
              exact hr (hsupport' r hne)) q hq
        have hlt : planeHeightDistanceOn S
            (shiftedMatchingHeight M' c') (matchingHeight N) < d := by
          have hdist' : planeHeightDistanceOn S (shiftedMatchingHeight M' c')
              (matchingHeight N) + 1 =
              planeHeightDistanceOn S (shiftedMatchingHeight M c) (matchingHeight N) := by
            simpa [M', c'] using hdist
          omega
        have hnext := ih _ hlt M' c' rfl hsupport'
        have hflip := planeRelativePerm_addFlip M N p h₀ h₁ h₂
        have hsigneq := planeRelativeSignOn_addFlip_eq T M M' N p hagree hagree' hflip
        calc
          planeRelativeSignOn T M N hagree = planeRelativeSignOn T M' N hagree' := hsigneq.symm
          _ = 1 := by simpa [T, M', c', hagree'] using hnext

/-- Finitely differing complete plane matchings have positive finite relative sign on
the finite carrier induced by their aligned height disagreement. -/
theorem planeRelativeSignOn_eq_one_of_finiteDisagreement
    (M N : PlaneHoneycombMatching)
    (hfinite : {v : HexVertex | M.mate v ≠ N.mate v}.Finite) :
    ∃ S : Finset HexCoord,
      ∃ hagree : ∀ q, q ∉ S → planeMatchingEquiv M q = planeMatchingEquiv N q,
        planeRelativeSignOn S M N hagree = 1 := by
  classical
  obtain ⟨c₀, hheightFinite⟩ :=
    matchingHeight_eq_const_off_finite_of_planeDisagreement M N hfinite
  let S₀ := hheightFinite.toFinset
  let c := -c₀
  have hsupport : ∀ q, shiftedMatchingHeight M c q ≠ matchingHeight N q → q ∈ S₀ := by
    intro q hq
    have hq' : matchingHeight M q - matchingHeight N q - c₀ ≠ 0 := by
      intro hz
      apply hq
      dsimp [shiftedMatchingHeight, c]
      omega
    have hmem : q ∈ hheightFinite.toFinset := hheightFinite.mem_toFinset.mpr hq'
    simpa [S₀] using hmem
  let S := planeHeightSignCarrier S₀
  let hagree : ∀ q, q ∉ S → planeMatchingEquiv M q = planeMatchingEquiv N q :=
    fun q hq => planeMatchingEquiv_eq_of_shiftedHeight_eq_off M N c S₀
      (by
        intro r hr
        by_contra hne
        exact hr (hsupport r hne)) q hq
  refine ⟨S, hagree, ?_⟩
  simpa [S, S₀, c] using
    planeRelativeSignOn_eq_one_of_heightSupport_aux S₀ N
      (planeHeightDistanceOn S₀ (shiftedMatchingHeight M c) (matchingHeight N))
      M c rfl hsupport

end TiltedIsing.Impl.Lozenge

end
