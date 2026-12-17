/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.Descent
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.TotallyComplex
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Norm

/-!
# Checks for the signs of genus characters on the narrow class of `(√d)`

Let `K = ℚ(√d)` be presented by `θ² = d`, let `J = [θ]⁺` be the narrow class of `(θ)`, and let
`χ_t` be the genus characters of `K`, indexed by the subsets `t` of the prime-discriminant
factorization of its discriminant `D`. For `d > 0` the value `χ_t(J)` is the sign of `∏ P ∈ t, P`
(`TauCeti.Multiquadratic.genusCharFunNarrowClassGroupHom_mkPrincipal_gen_eq_sign_prod`). This file
evaluates it in small cases.

* `d = p` for a prime `p ≡ 3 (mod 4)`, such as `3` or `7`, with `D = 4p = (-4) · (-p)`: both
  singleton characters are `-1` on `J` and do not descend to the class group, so `J` is not a
  square. The characters of index `∅` and `{-4, -p}` do descend.
* `d = 6`, `D = 24 = (-8) · (-3)`: both singleton characters are `-1` on `J`. The even prime
  discriminant is `-8`; with `8` the product would be `-24`.
* `d = 2`, `D = 8`: here `J = 1`, since `1 + √2` has norm `-1`, in agreement with the positive sign
  of the only prime discriminant `8`.
* `d = -1`, `D = -4`: here `J = 1`, so `χ_{-4}(J) = 1` although `-4` is negative. The sign formula
  needs `d > 0`.

The case `d = 34`, where every `χ_t` is `1` on `J` but `J ≠ 1`, is in
`TauCeti.NumberTheory.Multiquadratic.ThirtyFour.NarrowClassGroup`.
-/

public section

open Polynomial NumberField
open scoped NumberField

namespace TauCeti.Examples.Multiquadratic.GenusCharacterSign

open TauCeti.Multiquadratic

/-! ### The arithmetic characters at `-1` -/

/-- The characters of `-4` and `-8` are `-1` at `-1`, and that of `8` is `1`. -/
theorem genusCharFun_neg_one_of_even :
    genusCharFun {-4} (-1) = -1 ∧ genusCharFun {-8} (-1) = -1 ∧ genusCharFun {8} (-1) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [genusCharFun_neg_one_eq_sign_prod (by simp)] <;> simp

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-! ### `d = p` for a prime `p ≡ 3 (mod 4)`, with `D = 4p = (-4) · (-p)` -/

section PrimeThreeModFour

variable {p : ℕ}

/-- For a prime `p ≡ 3 (mod 4)` both `-4` and `-p` are prime discriminants. -/
theorem isPrimeDiscriminant_of_mem_neg_four_neg (hp : p.Prime) (hp3 : p % 4 = 3) :
    ∀ P ∈ ({-4, -(p : ℤ)} : Finset ℤ), IsPrimeDiscriminant P := by
  have h := isPrimeDiscriminant_oddPrimeDiscriminant hp (Nat.odd_iff.mpr (by omega))
  rw [oddPrimeDiscriminant_of_mod_four_eq_three hp3] at h
  simp [h]

/-- For a prime `p ≡ 3 (mod 4)` the discriminant of `ℚ(√p)` is `4p = (-4) · (-p)`. -/
theorem prod_neg_four_neg (hp3 : p % 4 = 3) :
    ∏ P ∈ ({-4, -(p : ℤ)} : Finset ℤ), P = fundamentalDiscriminant (p : ℤ) := by
  rw [Finset.prod_pair (by omega), fundamentalDiscriminant_of_mod_four_ne_one (by omega)]
  ring

/-- For a prime `p ≡ 3 (mod 4)` at most one of `-4` and `-p` is even. -/
theorem eq_of_isEvenPrimeDiscriminant_of_mem_neg_four_neg (hp : p.Prime) (hp3 : p % 4 = 3) :
    ∀ P ∈ ({-4, -(p : ℤ)} : Finset ℤ), ∀ P' ∈ ({-4, -(p : ℤ)} : Finset ℤ),
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P' :=
  fun _ hP _ hP' => eq_of_isEvenPrimeDiscriminant_of_prod_eq
    (isFundamentalDiscr_fundamentalDiscriminant (Nat.prime_iff_prime_int.mp hp).squarefree)
    (prod_neg_four_neg hp3) hP hP'

/-- **Both singleton genus characters of `ℚ(√p)`, `p ≡ 3 (mod 4)`, are `-1` on `[√p]⁺`.** -/
theorem genusChar_singleton_mkPrincipal_gen_eq_neg_one (hp : p.Prime) (hp3 : p % 4 = 3)
    (hmin : minpoly ℤ θ = X ^ 2 - C (p : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {P : ℤ} (hP : P ∈ ({-4, -(p : ℤ)} : Finset ℤ)) :
    genusCharFunNarrowClassGroupHom (isPrimeDiscriminant_of_mem_neg_four_neg hp hp3)
      (eq_of_isEvenPrimeDiscriminant_of_mem_neg_four_neg hp hp3) (prod_neg_four_neg hp3) hmin hgen
      (Nat.prime_iff_prime_int.mp hp).squarefree
      (Finset.singleton_subset_iff.mpr hP)
      (NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin))) = -1 := by
  have hp0 := hp.pos
  rw [Units.ext_iff, genusCharFunNarrowClassGroupHom_mkPrincipal_gen_eq_sign_prod _ _ _ _ _ _
    (by exact_mod_cast hp0), Finset.prod_singleton, Units.val_neg, Units.val_one,
    Int.sign_eq_neg_one_iff_neg]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP
  omega

/-- **The genus characters of `Cl(ℚ(√p))`, `p ≡ 3 (mod 4)`, are those of index `∅` and
`{-4, -p}`.** Neither singleton character descends from the narrow class group. -/
theorem existsUnique_comp_toClassGroup_eq_genusChar_iff (hp : p.Prime) (hp3 : p % 4 = 3)
    (hmin : minpoly ℤ θ = X ^ 2 - C (p : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {t : Finset ℤ} (hts : t ⊆ {-4, -(p : ℤ)}) :
    (∃! ψ : ClassGroup (𝓞 K) →* ℤˣ, ψ.comp NarrowClassGroup.toClassGroup =
        genusCharFunNarrowClassGroupHom (isPrimeDiscriminant_of_mem_neg_four_neg hp hp3)
          (eq_of_isEvenPrimeDiscriminant_of_mem_neg_four_neg hp hp3) (prod_neg_four_neg hp3) hmin
          hgen (Nat.prime_iff_prime_int.mp hp).squarefree hts) ↔
      t = ∅ ∨ t = {-4, -(p : ℤ)} := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hne : (-4 : ℤ) ≠ -(p : ℤ) := by omega
  rw [existsUnique_comp_toClassGroup_eq_genusCharFunNarrowClassGroupHom_iff _ _ _ _ _ _ hp0]
  have ht : t = ∅ ∨ t = {-4} ∨ t = {-(p : ℤ)} ∨ t = {-4, -(p : ℤ)} := by
    simpa only [← Finset.coe_inj, Finset.coe_empty, Finset.coe_insert, Finset.coe_singleton]
      using Set.subset_pair_iff_eq.mp
        (show (t : Set ℤ) ⊆ {-4, -(p : ℤ)} by simpa using Finset.coe_subset.mpr hts)
  rcases ht with rfl | rfl | rfl | rfl
  · simp
  · simp [Finset.ext_iff]
    omega
  · simp [Finset.ext_iff]
    omega
  · simp [Finset.prod_pair hne, hp.pos]

/-- **For `ℚ(√p)`, `p ≡ 3 (mod 4)`, the class `[√p]⁺` is not a square**, since the genus character
of index `{-4}` is `-1` on it. -/
theorem not_isSquare_mkPrincipal_gen (hp : p.Prime) (hp3 : p % 4 = 3)
    (hmin : minpoly ℤ θ = X ^ 2 - C (p : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ¬ IsSquare (NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin))) := by
  rintro ⟨A, hA⟩
  have h := genusChar_singleton_mkPrincipal_gen_eq_neg_one hp hp3 hmin hgen (P := -4) (by simp)
  rw [hA, map_mul, Int.units_mul_self] at h
  exact absurd h (by decide)

end PrimeThreeModFour

/-! ### `d = 6`, with `D = 24 = (-8) · (-3)` -/

/-- `-8` and `-3` are prime discriminants. -/
theorem isPrimeDiscriminant_of_mem_neg_eight_neg_three :
    ∀ P ∈ ({-8, -3} : Finset ℤ), IsPrimeDiscriminant P := by
  have h := isPrimeDiscriminant_oddPrimeDiscriminant Nat.prime_three (by decide)
  rw [oddPrimeDiscriminant_of_mod_four_eq_three (by norm_num)] at h
  simpa using h

/-- The discriminant of `ℚ(√6)` is `24 = (-8) · (-3)`. -/
theorem prod_neg_eight_neg_three :
    ∏ P ∈ ({-8, -3} : Finset ℤ), P = fundamentalDiscriminant (6 : ℤ) := by
  rw [fundamentalDiscriminant_of_mod_four_ne_one (by decide)]
  decide

/-- The radicand `6` is squarefree. -/
theorem squarefree_six : Squarefree (6 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
    ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

/-- **Both singleton genus characters of `ℚ(√6)` are `-1` on `[√6]⁺`.** -/
theorem genusChar_singleton_mkPrincipal_gen_eq_neg_one_six
    (hmin : minpoly ℤ θ = X ^ 2 - C (6 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {P : ℤ} (hP : P ∈ ({-8, -3} : Finset ℤ)) :
    genusCharFunNarrowClassGroupHom isPrimeDiscriminant_of_mem_neg_eight_neg_three
      (fun _ hP _ hP' => eq_of_isEvenPrimeDiscriminant_of_prod_eq
        (isFundamentalDiscr_fundamentalDiscriminant squarefree_six) prod_neg_eight_neg_three hP hP')
      prod_neg_eight_neg_three hmin hgen squarefree_six (Finset.singleton_subset_iff.mpr hP)
      (NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin))) = -1 := by
  rw [Units.ext_iff, genusCharFunNarrowClassGroupHom_mkPrincipal_gen_eq_sign_prod _ _ _ _ _ _
    (by norm_num), Finset.prod_singleton]
  fin_cases hP <;> rfl

/-! ### `d = 2`, with `D = 8` -/

/-- **In `ℚ(√2)` the unit `1 + √2` has norm `-1`.** -/
theorem exists_unit_eq_one_add_gen_and_norm_eq_neg_one
    (hmin : minpoly ℤ θ = X ^ 2 - C (2 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ∃ u : (𝓞 K)ˣ, (u : 𝓞 K) = 1 + θ ∧ Algebra.norm ℚ ((u : 𝓞 K) : K) = -1 := by
  have hθ : θ ^ 2 = 2 := by simpa using gen_sq hmin
  have hu : (1 + θ) * (θ - 1) = 1 := by linear_combination hθ
  refine ⟨⟨1 + θ, θ - 1, hu, by rw [mul_comm, hu]⟩, rfl, ?_⟩
  have h := TauCeti.NumberField.norm_int_add_mul_gen hmin hgen 1 1
  rw [Int.cast_one, one_mul] at h
  rw [← Algebra.coe_norm_int, h]
  norm_num

/-- **In `ℚ(√2)` the class `[√2]⁺` is trivial**, so every genus character is `1` on it. -/
theorem mkPrincipal_gen_eq_one
    (hmin : minpoly ℤ θ = X ^ 2 - C (2 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin)) = 1 :=
  (NarrowClassGroup.mkPrincipal_gen_eq_one_iff_exists_norm_eq_neg_one hmin hgen (by norm_num)).mpr
    ((exists_unit_eq_one_add_gen_and_norm_eq_neg_one hmin hgen).imp fun _ => And.right)

/-! ### `d = -1`, with `D = -4` -/

/-- The discriminant of `ℚ(√-1)` is `-4`. -/
theorem prod_neg_four : ∏ P ∈ ({-4} : Finset ℤ), P = fundamentalDiscriminant (-1) := by
  rw [fundamentalDiscriminant_of_mod_four_ne_one (by decide)]
  decide

/-- **The sign formula fails for imaginary quadratic fields.** For `ℚ(√-1)`, of discriminant `-4`,
the genus character of index `{-4}` is `1` on `[√-1]⁺`, which is trivial, while `-4` has sign
`-1`. -/
theorem genusChar_mkPrincipal_gen_ne_sign_prod_neg_one
    (hmin : minpoly ℤ θ = X ^ 2 - C (-1 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ((genusCharFunNarrowClassGroupHom (by simp) (by simp) prod_neg_four hmin hgen
      isUnit_neg_one.squarefree subset_rfl
      (NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin))) : ℤˣ) : ℤ) ≠
      (∏ P ∈ ({-4} : Finset ℤ), P).sign := by
  have := isTotallyComplex_of_minpoly_eq_X_sq_sub_C_of_neg hmin (by norm_num)
  rw [(NarrowClassGroup.toClassGroup_injective_iff_mkPrincipal_gen_eq_one hmin hgen).mp
    NarrowClassGroup.toClassGroup_injective, map_one]
  decide

end TauCeti.Examples.Multiquadratic.GenusCharacterSign
