/-
Copyright (c) 2026 Tu Nombre. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tu Nombre
-/

import Mathlib.Tactic

/-! Hay que poner un título. -/


def preimagen {A B : Type*} (f : A → B) (S : Set B) : Set A := {a | f a ∈ S}
def imagen {A B : Type*} (f : A → B) (S : Set A) : Set B := {b | ∃ (a : A), a ∈ S ∧ f a = b}

variable {I : Type*} (X : I → Type*) (Producto : (i : I) → X i)
