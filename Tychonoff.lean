--import Tychonoff.Basic
import Tychonoff.Compacidad
import Tychonoff.topProducto

/-! # En este archivo enunciaremos y demostraremos el teorema de Tychonoff.

    Observación: normalmente, se llama teorema de Tychonoff a la siguiente implicación:
    "dada una familia arbitraria de espacios topológicos, si todos ellos son compactos,
    entonces el espacio topológico producto también es compacto."
    Eso es lo que demostró Tychonoff en 1935.
    Sin embargo, el recíproco también es cierto (si el producto es compacto, cada uno
    de los factores también lo es), lo que pasa es que esta segunda implicación es mucho
    más sencilla de demostrar y, por lo tanto, el resultado protagonista por su dificultad
    es la primera implicación.

    Aún así, nosotros llamaremos teorema de Tychonoff a la doble implicación por completitud.
-/



/-! Por fin podemos escribir el enunciado del teorema de Tychonoff.
    Para que el enunciado sea más limpio, vamos a escribir los argumentos
    fuera del teorema (en un variable (...)) y comentamos esta versión.
    La I la podemos poner como variable implícita porque se deduce de X.

theorem Tychonoff (I : Type*) (X : I → Type*) [Nonempty I] [∀ (i : I), TopologicalSpace (X i)]
  : (∀ (i : I), compacto (X i)) ↔ @compacto ((i :I) → X i) (et_producto X) := by
    constructor
    · sorry
    · sorry
-/

variable {I : Type*} (X : I → Type*) [Nonempty I] [∀ (i : I), TopologicalSpace (X i)]

theorem Tychonoff : (∀ (i : I), compacto (X i)) ↔ @compacto ((i : I) → X i) (et_producto X) := by
  constructor
  · sorry
  · sorry



#check Tychonoff
