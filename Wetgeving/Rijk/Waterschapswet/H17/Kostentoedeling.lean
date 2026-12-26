import Basis.Kalender
import Basis.Tijd
import Basis.Verwijzing

/-!
# Waterschapswet, art. 120: wie welk deel van het waterbeheer betaalt

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Sinds 1 januari 2026 (Stb. 2025, 63) volgt het deel van de grond- en natuureigenaren uit een formule met een gebroken macht, in plaats van uit de waarde van de zaken. Percentages staan hier in duizendsten van een procent: 100.000 is alles.
-/

namespace Wetgeving.Waterschapswet

/-! ## Art. 120 lid 2 en 3: de ingezetenen -/

/-- Art. 120 lid 2: het laagste en hoogste percentage voor de ingezetenen, naar inwoners per vierkante kilometer. -/
@[artikel "120" 2]
def art120_lid2_bereik (inwoners km2 : Nat) : Nat × Nat := if inwoners ≤ 500 * km2 then (20, 30) else if inwoners ≤ 1000 * km2 then (31, 40) else (41, 50)

/-- Art. 120 lid 3: het hoogste percentage als het algemeen bestuur het wegens gebiedskenmerken verhoogt. -/
@[artikel "120" 3]
def art120_lid3_maximum (inwoners km2 : Nat) : Nat := if inwoners ≤ 500 * km2 then 40 else if inwoners ≤ 1000 * km2 then 50 else 60

/-- Art. 120 lid 2 en 3: mag dit kostendeel voor de ingezetenen? `verhoogd`: het algemeen bestuur beroept zich op gebiedskenmerken. In duizendsten van een procent. -/
@[artikel "120" 2, artikel "120" 3]
def ingezetenendeelMag (inwoners km2 deel : Nat) (verhoogd : Bool) : Bool :=
  let (laagste, hoogste) := art120_lid2_bereik inwoners km2
  decide (1000 * laagste ≤ deel) && decide (deel ≤ 1000 * if verhoogd then art120_lid3_maximum inwoners km2 else hoogste)

/-- **Hoe dichter bevolkt, hoe meer de inwoners betalen.** De grenzen liggen bij precies 500 en 1000 inwoners per vierkante kilometer; verhogen kan met tien procentpunten. Een aandeel van 30,5% bestaat zonder verhoging nergens. -/
theorem ingezetenendeel_grenzen : [500, 501, 1000, 1001].map (art120_lid2_bereik · 1) = [(20, 30), (31, 40), (31, 40), (41, 50)] ∧ [500, 501, 1000, 1001].map (art120_lid3_maximum · 1) = [40, 50, 50, 60] ∧
    [100, 700, 2000].all (fun d => !ingezetenendeelMag d 1 30500 false) = true ∧ ingezetenendeelMag 100 1 30500 true = true ∧ ingezetenendeelMag 100 1 19999 true = false ∧ ingezetenendeelMag 100 1 40000 true = true ∧ ingezetenendeelMag 100 1 40001 true = false ∧
    ingezetenendeelMag 2000 1 50000 false = true ∧ ingezetenendeelMag 2000 1 50001 false = false := by decide

/-! ## Art. 120 lid 4 en 5: de formules -/

/-- Een formule `coefficient × (hectaren per 1000 inwoners) ^ exponent`. De coëfficiënt en de exponent staan in tienmiljoensten. -/
@[artikel "120" 4, artikel "120" 5]
structure Kostenformule where
  coefficient : Nat
  exponent : Nat
  deriving DecidableEq, Repr

/-- Art. 120 lid 4: 0,0029317 × A^0,7414854, voor ongebouwde zaken die geen natuurterrein zijn. -/
@[artikel "120" 4]
def formuleOngebouwd : Kostenformule := ⟨29317, 7414854⟩

/-- Art. 120 lid 5: 0,0000224 × B^1,1938609, voor natuurterreinen. -/
@[artikel "120" 5]
def formuleNatuur : Kostenformule := ⟨224, 11938609⟩

/-- Een getal zoals de wet het schrijft, zoals "0,0029317", in tienmiljoensten. -/
def decimaal (cijfers : List Nat) : Nat := (cijfers ++ List.replicate (7 - cijfers.length) 0).foldl (fun n c => 10 * n + c) 0

/-- **De formules staan er cijfer voor cijfer zoals in het Staatsblad**: 0,0029317 × A^0,7414854 en 0,0000224 × B^1,1938609. Eén verkeerd cijfer verschuift bij grote waterschappen miljoenen euro's. -/
theorem formules_cijfers : formuleOngebouwd = ⟨decimaal [0, 0, 2, 9, 3, 1, 7], decimaal [7, 4, 1, 4, 8, 5, 4]⟩ ∧ formuleNatuur = ⟨decimaal [0, 0, 0, 0, 2, 2, 4], 10000000 + decimaal [1, 9, 3, 8, 6, 0, 9]⟩ := by decide

/-- De noemer waarin coëfficiënt en exponent zijn geschreven: tien miljoen. -/
@[irreducible] def schaal : Nat := 10000000

/-- De uitkomst van de formule is hoogstens `deel` duizendsten van een procent. Interpretatiekeuze: de uitkomst is een fractie, dus 0,089 is 8,9% (`formule_letterlijk`). Zonder worteltrekken geschreven: beide kanten zijn tot de macht tien miljoen verheven. -/
@[artikel "120" 4, artikel "120" 5]
def Kostenformule.hoogstens (f : Kostenformule) (hectaren inwoners deel : Nat) : Prop :=
  f.coefficient ^ schaal * (1000 * hectaren) ^ f.exponent ≤ (100 * deel) ^ schaal * inwoners ^ f.exponent

/-- Idem: de uitkomst is minstens `deel`. -/
@[artikel "120" 4, artikel "120" 5]
def Kostenformule.minstens (f : Kostenformule) (hectaren inwoners deel : Nat) : Prop :=
  (100 * deel) ^ schaal * inwoners ^ f.exponent ≤ f.coefficient ^ schaal * (1000 * hectaren) ^ f.exponent

/-- Rekenregel: een iets grotere exponent `n / d` geeft een bovengrens, zolang er ten minste één hectare per duizend inwoners is. -/
theorem macht_boven {c x a q t N : Nat} (n d : Nat) (hd : 0 < d) (hq : q ≤ a) (ha : 0 < a) (he : t * d ≤ n * N) (h : c ^ d * a ^ n ≤ x ^ d * q ^ n) : c ^ N * a ^ t ≤ x ^ N * q ^ t := by
  refine (Nat.pow_le_pow_iff_left (Nat.pos_iff_ne_zero.mp hd)).mp ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he
  have h1 := Nat.pow_le_pow_left h N
  simp only [Nat.mul_pow, ← Nat.pow_mul] at h1 ⊢
  rw [hk, Nat.pow_add, Nat.pow_add] at h1
  have h2 : q ^ k ≤ a ^ k := Nat.pow_le_pow_left hq k
  have h3 : c ^ (d * N) * a ^ (t * d) * a ^ k ≤ x ^ (d * N) * q ^ (t * d) * a ^ k := by
    calc c ^ (d * N) * a ^ (t * d) * a ^ k = c ^ (d * N) * (a ^ (t * d) * a ^ k) := Nat.mul_assoc ..
      _ ≤ x ^ (d * N) * (q ^ (t * d) * q ^ k) := h1
      _ = x ^ (d * N) * q ^ (t * d) * q ^ k := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  rw [Nat.mul_comm N d]
  exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos ha)

/-- Rekenregel: een iets kleinere exponent geeft een ondergrens. -/
theorem macht_onder {c x a q t N : Nat} (n d : Nat) (hd : 0 < d) (hq : q ≤ a) (he : n * N ≤ t * d) (h : x ^ d * q ^ n ≤ c ^ d * a ^ n) : x ^ N * q ^ t ≤ c ^ N * a ^ t := by
  refine (Nat.pow_le_pow_iff_left (Nat.pos_iff_ne_zero.mp hd)).mp ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he
  have h1 := Nat.pow_le_pow_left h N
  simp only [Nat.mul_pow, ← Nat.pow_mul] at h1 ⊢
  rw [hk, Nat.pow_add, Nat.pow_add, Nat.mul_comm N d, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul h1 (Nat.pow_le_pow_left hq k)

/-- **Een plattelandswaterschap met 100.000 hectare boerenland en een half miljoen inwoners rekent de boeren 14,9% van de kosten toe**: tussen 14,89% en 14,92%. In een stedelijk gebied met 20.000 hectare en een miljoen inwoners is het 2,7%. Tien keer zoveel
hectaren per inwoner geeft dus ruim vijf keer zoveel aandeel, niet tien keer. -/
theorem formuleOngebouwd_uitkomst : formuleOngebouwd.minstens 100000 500000 14890 ∧ formuleOngebouwd.hoogstens 100000 500000 14920 ∧ formuleOngebouwd.minstens 20000 1000000 2700 ∧ formuleOngebouwd.hoogstens 20000 1000000 2705 :=
  ⟨macht_onder 261 352 (by decide) (by decide) (by decide +kernel) (by decide +kernel), macht_boven 109 147 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    macht_onder 261 352 (by decide) (by decide) (by decide +kernel) (by decide +kernel), macht_boven 109 147 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩

/-- **Natuur betaalt weinig, maar met meer natuur stijgt het aandeel sneller dan de oppervlakte**: 10.000 hectare op een half miljoen inwoners is 0,08%, vijf keer zoveel natuur bijna zeven keer zoveel: 0,55%. -/
theorem formuleNatuur_uitkomst : formuleNatuur.minstens 10000 500000 79 ∧ formuleNatuur.hoogstens 10000 500000 81 ∧ formuleNatuur.minstens 50000 500000 546 ∧ formuleNatuur.hoogstens 50000 500000 548 :=
  ⟨macht_onder 388 325 (by decide) (by decide) (by decide +kernel) (by decide +kernel), macht_boven 117 98 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    macht_onder 388 325 (by decide) (by decide) (by decide +kernel) (by decide +kernel), macht_boven 117 98 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩

/-- **Naar de letter betaalt de landbouw bijna niets.** Het kostendeel wordt "vastgesteld in procenten volgens de formule"; de uitkomst van 0,149 zou dan 0,149% zijn in plaats van 14,9%. Letterlijk haalt zelfs een half miljoen hectare op een half miljoen
inwoners de ene hele procent niet: daarvoor is een uitkomst van 1 nodig. Gelezen is de uitkomst als fractie, want anders zouden eigenaren van gebouwen alles betalen wat de inwoners niet betalen. -/
theorem formule_letterlijk : formuleOngebouwd.hoogstens 500000 500000 99999 ∧ formuleOngebouwd.minstens 500000 500000 49000 :=
  ⟨macht_boven 109 147 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), macht_onder 261 352 (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩

/-! ## Art. 120 lid 1 en 6–9: de toedeling in de verordening -/

/-- Een toedeling van de kosten in de verordening, in duizendsten van een procent (art. 120 lid 1 en 6). -/
@[artikel "120" 1, artikel "120" 6]
structure Kostentoedeling where
  ingezetenen : Nat
  ongebouwd : Nat
  natuur : Nat
  deriving DecidableEq, Repr

/-- Art. 120 lid 6: eigenaren van gebouwen betalen "het kostendeel dat resteert". -/
@[artikel "120" 6]
def Kostentoedeling.gebouwd (k : Kostentoedeling) : Nat := 100000 - (k.ingezetenen + k.ongebouwd + k.natuur)

/-- Waarop een afwijking van de formule berust (art. 120 lid 7). -/
@[artikel "120" 7]
inductive Afwijkingsgrond where
  /-- a: bij verordening, wegens gebiedskenmerken. -/
  | verordening
  /-- b: volgens percentages per gebiedskenmerk uit een algemene maatregel van bestuur; `voorhang`: het ontwerp lag vier weken bij beide Kamers (lid 9). -/
  | amvb (voorhang : Bool)
  deriving DecidableEq, Repr

/-- Art. 120 lid 7 en 9: het hoogste percentage waarmee een kostendeel mag worden verhoogd of verlaagd. -/
@[artikel "120" 7, artikel "120" 9]
def Afwijkingsgrond.maximum : Afwijkingsgrond → Nat
  | .verordening => 30
  | .amvb voorhang => if voorhang then 50 else 0

/-- Art. 120 lid 7: mag het kostendeel van `volgensFormule` naar `vastgesteld`? Interpretatiekeuze: "30% per kostendeel" is een deel van het kostendeel zelf, geen procentpunten. -/
@[artikel "120" 7]
def afwijkingMag (volgensFormule vastgesteld : Nat) (g : Afwijkingsgrond) : Bool := decide (100 * vastgesteld ≤ (100 + g.maximum) * volgensFormule) && decide ((100 - g.maximum) * volgensFormule ≤ 100 * vastgesteld)

/-- Art. 120: is de toedeling toegestaan? `ongebouwd` en `natuur` zijn vergeleken met de uitkomst van de formule. -/
@[artikel "120" 1, artikel "120" 2, artikel "120" 3, artikel "120" 6, artikel "120" 7]
def Kostentoedeling.toegestaan (k : Kostentoedeling) (inwoners km2 formuleOngebouwd formuleNatuur : Nat) (verhoogd : Bool) (g : Afwijkingsgrond) : Bool :=
  ingezetenendeelMag inwoners km2 k.ingezetenen verhoogd && afwijkingMag formuleOngebouwd k.ongebouwd g && afwijkingMag formuleNatuur k.natuur g && decide (k.ingezetenen + k.ongebouwd + k.natuur ≤ 100000)

/-- **Alles wat inwoners, boeren en natuur niet betalen, komt bij de eigenaren van huizen en bedrijven.** Samen is het precies honderd procent. -/
theorem kostentoedeling_sluit (k : Kostentoedeling) (i m f n : Nat) (v : Bool) (g : Afwijkingsgrond) (h : k.toegestaan i m f n v g = true) : k.ingezetenen + k.ongebouwd + k.natuur + k.gebouwd = 100000 ∧ k.gebouwd ≤ 80000 := by
  simp only [Kostentoedeling.toegestaan, Bool.and_eq_true, decide_eq_true_eq, ingezetenendeelMag] at h
  obtain ⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, h4⟩ := h
  have h5 : 20 ≤ (art120_lid2_bereik i m).1 := by unfold art120_lid2_bereik; split <;> (try split) <;> decide
  simp only [Kostentoedeling.gebouwd]; omega

/-- Dertig procent erbij of eraf mag zelf, vijftig alleen na een algemene maatregel van bestuur die langs de Kamers ging. -/
theorem afwijking_grenzen (v : Bool) : afwijkingMag 10000 13000 .verordening = true ∧ afwijkingMag 10000 13001 .verordening = false ∧ afwijkingMag 10000 7000 .verordening = true ∧ afwijkingMag 10000 6999 .verordening = false ∧ afwijkingMag 10000 15000 (.amvb v) = v ∧
    afwijkingMag 10000 15001 (.amvb v) = false ∧ afwijkingMag 10000 5000 (.amvb v) = v ∧ afwijkingMag 10000 4999 (.amvb v) = false ∧ (Kostentoedeling.mk 35000 14900 80).toegestaan 400000 1200 14900 80 true .verordening = true ∧
    (Kostentoedeling.mk 35000 14900 80).toegestaan 400000 1200 14900 80 false .verordening = false ∧ (Kostentoedeling.mk 35000 14900 80).gebouwd = 50020 ∧ (Kostentoedeling.mk 25000 20000 80).toegestaan 400000 1200 14900 80 true .verordening = false ∧
    (Kostentoedeling.mk 25000 14900 120).toegestaan 400000 1200 14900 80 true .verordening = false := by cases v <;> decide

/-- Art. 120 lid 9: kan de voordracht voor de algemene maatregel van bestuur op deze dag? Vier weken nadat het ontwerp aan beide Kamers is overgelegd. -/
@[artikel "120" 9]
def art120_lid9_voordrachtMag (overlegging voordracht : Dag) : Bool := decide (overlegging + weken 4 ≤ voordracht)

/-- Art. 120 lid 8: moet de verordening op deze dag zijn herzien? Ten minste eenmaal in de vijf jaren. -/
@[artikel "120" 8]
def art120_lid8_verouderd (laatsteHerziening dag : Dag) : Bool := decide (Kalender.jarenLater laatsteHerziening 5 < dag)

/-- Een toedeling uit 2026 moet uiterlijk op 1 januari 2031 opnieuw zijn bekeken. -/
theorem kostentoedeling_termijnen (d : Dag) : let begin_ := Datum.nr ⟨2026, 1, 1⟩
    art120_lid8_verouderd begin_ (Datum.nr ⟨2031, 1, 1⟩) = false ∧ art120_lid8_verouderd begin_ (Datum.nr ⟨2031, 1, 2⟩) = true ∧ art120_lid9_voordrachtMag d (d + 28) = true ∧ art120_lid9_voordrachtMag d (d + 27) = false := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩ <;> simp [art120_lid9_voordrachtMag, weken]

end Wetgeving.Waterschapswet
