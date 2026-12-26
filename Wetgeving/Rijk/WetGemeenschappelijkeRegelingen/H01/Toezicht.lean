import Wetgeving.Rijk.Grondwet.H06.RechterlijkeMacht
import Wetgeving.Rijk.Grondwet.H07.Decentraal
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen

/-!
# Wet gemeenschappelijke regelingen, art. 19b, 28 en 29: toezicht en geschillen

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

Wie toezicht houdt, verschilt per hoofdstuk. De hoofdregel is eenvoudig: doet er een provincie mee, dan is het de minister, anders zijn het gedeputeerde staten.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-- Wie toezicht houdt op een samenwerkingsverband. -/
@[artikel "19b" 1, artikel "20" 2, artikel "28" 1, artikel "34" 2, artikel "129" 1]
inductive Toezichtsorgaan where
  | gedeputeerdeStaten
  /-- Onze Minister van Binnenlandse Zaken en Koninkrijksrelaties. -/
  | ministerBZK
  /-- "Onze Ministers": elke minister. -/
  | elkeMinister
  /-- De Rijksvertegenwoordiger voor Bonaire, Sint Eustatius en Saba. -/
  | rijksvertegenwoordiger
  /-- Het College financieel toezicht Bonaire, Sint Eustatius en Saba (art. 134 en 135). -/
  | collegeFinancieelToezicht
  deriving DecidableEq, Repr

/-- Wie de ontheffing van art. 20 lid 2 verleent en de begroting ontvangt: gedeputeerde staten (hoofdstuk I, III en V), of de minister van BZK als een provincie meedoet (II, IV, VI en VII). Een
provincie zou anders toezicht houden op zichzelf. -/
@[artikel "20" 2, artikel "41" 1, artikel "52" 1, artikel "74" 1, artikel "84" 1, artikel "126"]
def Hoofdstuk.toezicht (h : Hoofdstuk) : Toezichtsorgaan :=
  if h == .caribisch then .rijksvertegenwoordiger else if h.metProvincie then .ministerBZK else .gedeputeerdeStaten

vereist WetOpenbareLichamenBES art "1" lid 1 voor Hoofdstuk.toezicht omdat "onder d: de Rijksvertegenwoordiger (art. 126 onder a)"

/-- De verdeling per hoofdstuk, van I tot en met VII en XIa. -/
theorem toezicht_tabel : (Hoofdstuk.europees ++ [Hoofdstuk.caribisch]).map (·.toezicht) = [.gedeputeerdeStaten, .ministerBZK, .gedeputeerdeStaten, .ministerBZK, .gedeputeerdeStaten, .ministerBZK, .ministerBZK,
    .rijksvertegenwoordiger] := by decide

/-- Art. 19b lid 1: aan wie het bestuur "desgevraagd van bericht en raad" dient. Met een provincie erbij is dat elke minister (art. 41, 52, 74 en 84, onder c); anders de minister van BZK en het
provinciebestuur. -/
@[artikel "19b" 1, artikel "41" 1, artikel "52" 1, artikel "74" 1, artikel "84" 1]
def Hoofdstuk.magInlichtingenVragen (h : Hoofdstuk) (t : Toezichtsorgaan) : Bool :=
  if h.metProvincie then t == .elkeMinister || t == .ministerBZK else t == .ministerBZK || (t == .gedeputeerdeStaten && h != .caribisch)

/-- **Een vakminister kan alleen inlichtingen vragen als er een provincie meedoet.** De minister van BZK kan dat altijd. -/
theorem inlichtingen_tabel (h : Hoofdstuk) : h.magInlichtingenVragen .ministerBZK = true ∧ h.magInlichtingenVragen .elkeMinister = h.metProvincie ∧
    (h.magInlichtingenVragen .gedeputeerdeStaten = true ↔ h.toezicht = .gedeputeerdeStaten) := by cases h <;> decide

/-- Art. 19b lid 2: de deelnemers horen welk verzoek er was en wat erin stond. -/
@[artikel "19b" 2]
def deelnemersIngelicht (vanVerzoek vanInhoud : Bool) : Bool := vanVerzoek && vanInhoud

/-- Alleen melden dát er iets is gevraagd, is niet genoeg. -/
theorem deelnemersIngelicht_beide (a b : Bool) : deelnemersIngelicht a b = true ↔ a = true ∧ b = true := by simp [deelnemersIngelicht]

/-! ## Geschillen (art. 28) -/

/-- Een geschil tussen deelnemers, of tussen een deelnemer en het samenwerkingsverband (art. 28 lid 1). -/
@[artikel "28" 1]
structure Geschil where
  zaak : Grondwet.Zaak := .bestuursgeschil
  /-- Een wet draagt de beslissing op aan de rechter (art. 112 lid 2 Grondwet). -/
  opgedragenAanRechter : Bool := false
  /-- Het gaat over de toepassing van de regeling, "in de ruimste zin". -/
  overToepassing : Bool := true
  deriving DecidableEq, Repr

/-- Wie een geschil beslist. -/
@[artikel "28" 1]
inductive Beslechter where
  | rechter
  | toezichtsorgaan (t : Toezichtsorgaan)
  /-- De regering, op grond van art. 136 Grondwet. -/
  | koninklijkBesluit
  deriving DecidableEq, Repr

/-- In welke hoofdstukken art. 28 geldt: I, III (art. 50a), V (art. 62), en als art. 129 in Caribisch Nederland. Art. 41, 52, 74 en 84 gaan maar tot en met art. 26. -/
@[artikel "28" 1, artikel "41" 1, artikel "50a" 1, artikel "52" 1, artikel "62", artikel "74" 1, artikel "84" 1, artikel "129" 1]
def Hoofdstuk.eigenGeschillenregeling (h : Hoofdstuk) : Bool := !h.metProvincie

/-- Art. 28 lid 1 en 129 lid 1 met art. 112 en 136 Grondwet: burgerlijke geschillen en wat een wet aan de rechter opdraagt, gaan naar de rechter. De rest gaat naar gedeputeerde staten of de
Rijksvertegenwoordiger, en zonder zo'n regel naar de regering. -/
@[artikel "28" 1, artikel "129" 1]
def Geschil.beslechter (g : Geschil) (h : Hoofdstuk) : Beslechter :=
  match Grondwet.art136_beslecht (g.zaak != .bestuursgeschil || g.opgedragenAanRechter) (if h.eigenGeschillenregeling && g.overToepassing then .wet else .geen) with
  | .rechterlijkeMacht => .rechter
  | .anderBijDeWet => .toezichtsorgaan h.toezicht
  | .koninklijkBesluit => .koninklijkBesluit

/-- **Ruziën twee gemeenten over hun regeling, dan beslist de provincie; ruziën twee provincies, dan de regering.** Voor elke regeling waaraan een provincie meedoet, ontbreekt een eigen
geschillenregeling. -/
theorem geschil_tabel : (Hoofdstuk.europees ++ [Hoofdstuk.caribisch]).map (Geschil.beslechter {}) = [.toezichtsorgaan .gedeputeerdeStaten, .koninklijkBesluit, .toezichtsorgaan .gedeputeerdeStaten, .koninklijkBesluit,
    .toezichtsorgaan .gedeputeerdeStaten, .koninklijkBesluit, .koninklijkBesluit, .toezichtsorgaan .rijksvertegenwoordiger] := by decide

/-- **Een onbetaalde rekening gaat naar de burgerlijke rechter**, ook tussen deelnemers. En gaat het geschil niet over de regeling, dan heeft de provincie er niets over te zeggen. -/
theorem geschil_grenzen (h : Hoofdstuk) (r o : Bool) : (Geschil.mk .burgerlijkRecht r o).beslechter h = .rechter ∧ (Geschil.mk .bestuursgeschil true o).beslechter h = .rechter ∧
    (Geschil.mk .bestuursgeschil false false).beslechter h = .koninklijkBesluit := by cases h <;> cases r <;> cases o <;> decide

/-- De beslissing op een geschil, met de opdracht aan een bestuur (art. 28 lid 2 en 3). -/
@[artikel "28" 2, artikel "28" 3, artikel "129" 2, artikel "129" 3]
structure Geschilbeslissing where
  /-- Lid 2: de laatste dag waarop het bestuur zelf kan besluiten. -/
  termijn : Dag
  genomen : Option Dag := none
  spoedeisend : Bool := false
  deriving DecidableEq, Repr

/-- Art. 28 lid 2 en 3: neemt de beslechter op dag `d` het besluit zelf? Als de termijn is verstreken, of meteen bij spoed. -/
@[artikel "28" 2, artikel "28" 3, artikel "129" 2, artikel "129" 3]
def Geschilbeslissing.zelfBesluiten (b : Geschilbeslissing) (d : Dag) : Bool := b.spoedeisend || (decide (b.termijn < d) && !b.genomen.any fun g => decide (g ≤ b.termijn))

/-- **Wie een opdracht laat liggen, krijgt het besluit van een ander.** Op tijd besluiten voorkomt dat; een dag te laat niet. -/
theorem geschil_opdracht : let b : Geschilbeslissing := { termijn := 10 }
    [10, 11].map b.zelfBesluiten = [false, true] ∧ { b with genomen := some 10 }.zelfBesluiten 11 = false ∧ { b with genomen := some 11 }.zelfBesluiten 11 = true ∧ { b with spoedeisend := true }.zelfBesluiten 1 = true := by decide

/-! ## Over de provinciegrens (art. 29) -/

/-- Art. 29: welke provincie bevoegd is als gemeenten uit meer provincies meedoen: die van de plaats van vestiging. -/
@[artikel "29", artikel "50a" 1, artikel "62"]
def bevoegdeProvincie {P : Type} (vestiging : P) (_deelnemers : List P) : P := vestiging

/-- Art. 29: met welke andere provincies overleg nodig is, en wie besluiten ook meegedeeld krijgt. -/
@[artikel "29", artikel "50a" 1, artikel "62"]
def betrokkenProvincies {P : Type} [DecidableEq P] (vestiging : P) (deelnemers : List P) : List P := (deelnemers.filter (· != vestiging)).eraseDups

/-- De bevoegde provincie overlegt niet met zichzelf, wel met elke andere waar een deelnemer ligt. -/
theorem provincies_verdeling {P : Type} [DecidableEq P] (v : P) (l : List P) (p : P) : p ∈ betrokkenProvincies v l ↔ p ∈ l ∧ p ≠ bevoegdeProvincie v l := by
  simp [betrokkenProvincies, bevoegdeProvincie, List.mem_eraseDups]

/-- Liggen er meer deelnemers in dezelfde provincie, dan telt die provincie één keer. -/
theorem provincies_eenKeer : betrokkenProvincies 1 [1, 2, 2, 3, 1, 3] = [2, 3] := by decide

end Wetgeving.WetGemeenschappelijkeRegelingen
