# Оценки длины порождающих множеств матричных алгебр

Пусть $F$ — произвольное поле, $n\ge 1$ — целое число, а $S\subseteq M_n(F)$ порождает $M_n(F)$ как $F$-алгебру с единицей. Обозначим через $W_k(S)$ линейную оболочку всех произведений не более чем $k$ матриц из $S$. Пустое произведение равно единичной матрице.

**Длиной** множества $S$ называется число

$$
\ell(S)=\min\{k\in\mathbb{Z}_{\ge 0}\mid W_k(S)=M_n(F)\}.
$$

## Теоремы

Три оценки сформулированы и доказаны в [MatrixLength.lean](MatrixLength.lean).

| Порядок матриц | Оценка | Теорема Lean |
| --- | --- | --- |
| $n\ge 1$ | $\ell(S)\le \frac{3}{\sqrt{2}}n-2$ | `MatrixLength.length_le_linear` |
| $1\le n\le 33$ | $\ell(S)\le 2n-2$ | `MatrixLength.length_le_of_dim_le_33` |
| Нечётное $n$, $1\le n\le 43$ | $\ell(S)\le 2n-2$ | `MatrixLength.length_le_of_odd_dim_le_43` |

В [MatrixLength/Basic.lean](MatrixLength/Basic.lean) обозначениям $M_n(F)$, $W_k(S)$ и $\ell(S)$ соответствуют `Mat F n`, `words S k` и `length S`. Условие `[NeZero n]` задаёт положительный порядок матриц, а `Algebra.adjoin F S = ⊤` означает, что $S$ порождает всю алгебру.

## Проверка в Lean

1. Установите Git и [Lean через elan](https://lean-lang.org/install/). После установки откройте новый терминал.
2. Перейдите в корневой каталог проекта, содержащий `lakefile.toml`. При первой проверке нужен доступ к интернету. Версии [Lean 4.36.0](lean-toolchain) и [Mathlib v4.36.0](lake-manifest.json) зафиксированы в проекте.
3. Выполните команды по порядку.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Check.lean
```

Первая команда загружает скомпилированные файлы Mathlib. Для повторной проверки достаточно двух последних команд.

При успешной сборке `lake build` выводит `Build completed successfully`. Затем [Check.lean](Check.lean) выводит список аксиом для каждой из трёх теорем. Ожидаемый вывод для первой теоремы имеет вид

```text
'MatrixLength.length_le_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Для двух остальных теорем список аксиом тот же. Зависимость от любой другой аксиомы, в том числе при использовании `sorry`, приводит к ошибке проверки.

## Структура доказательства

Заключительные шаги собраны в [MatrixLength/Bounds.lean](MatrixLength/Bounds.lean).

1. Лемма `orbit_length_bound` объединяет [оценку орбит](MatrixLength/Orbit/Limit.lean) с [подсчётом размерностей](MatrixLength/Orbit/Area.lean). Лемма `orbit_pair_slope` выводит из неё асимптотическую оценку для порождающих пар.
2. Для произвольного $n$ лемма `rational_bound` применяет [оценку через степень минимального многочлена](MatrixLength/Amplification/Slope.lean) над алгебраическим замыканием. Лемма `length_sq_le` даёт неравенство $2(\ell(S)+2)^2\le 9n^2$, из которого следует первая теорема.
3. Для $n\le 43$ лемма `length_le_small` использует [взвешенную оценку](MatrixLength/Amplification/Companion.lean) с коэффициентом $1061/500>3/\sqrt{2}$. Если $\ell(S)>2n-2$, то $n\ge 33$ и $n=2D$, где $D$ — [максимальная степень минимального многочлена](MatrixLength/Degree/Maximum.lean) матрицы из линейной оболочки $S\cup\{I\}$ над алгебраическим замыканием. Таким образом, $n$ должно быть чётным и не меньше 34. Это исключает нарушение оценки в обоих указанных случаях.
