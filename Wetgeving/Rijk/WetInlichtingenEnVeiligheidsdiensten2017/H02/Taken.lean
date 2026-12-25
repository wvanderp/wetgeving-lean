import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H01.Begrippen

/-!
# Wiv 2017, hoofdstuk 2: taken, overleg en geïntegreerde aanwijzing (art. 3–12)

Bron: zie `H01/Begrippen.lean`.

De taak bepaalt veel van wat later in de wet volgt: alleen voor `onderzoekstaak` mag een dienst bijzondere bevoegdheden
inzetten (art. 28 lid 1) en alleen daarover gaan het overleg (art. 3 lid 2) en de geïntegreerde aanwijzing (art. 6).
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-- Art. 8 lid 2 en 10 lid 2: de taken. De letters verschillen per dienst; zie `Taak.onderdeel`. -/
@[artikel "8" 2, artikel "10" 2]
inductive Taak where
  /-- AIVD a: organisaties en personen die een ernstig vermoeden van gevaar geven. -/
  | onderzoekGevaar
  /-- MIVD a: andere mogendheden en de internationale rechtsorde. -/
  | onderzoekKrijgsmachten
  /-- MIVD c: onderzoek voor maatregelen ter bescherming van de krijgsmacht. -/
  | onderzoekBeschermingKrijgsmacht
  /-- AIVD d, MIVD e. -/
  | onderzoekAndereLanden
  /-- AIVD b, MIVD b: Wet veiligheidsonderzoeken. -/
  | veiligheidsonderzoeken
  /-- AIVD c, MIVD d. -/
  | bevorderenMaatregelen
  /-- AIVD e, MIVD f: dreigings- (en risico)analyses. -/
  | dreigingsanalyses
  /-- AIVD f, MIVD g: mededeling op verzoek over personen of instanties (naslag). -/
  | naslag
  deriving DecidableEq, Repr

def Taak.alle : List Taak :=
  [.onderzoekGevaar, .onderzoekKrijgsmachten, .onderzoekBeschermingKrijgsmacht, .onderzoekAndereLanden, .veiligheidsonderzoeken,
    .bevorderenMaatregelen, .dreigingsanalyses, .naslag]

/-- Het onderdeel van art. 8 lid 2 (AIVD) of 10 lid 2 (MIVD) dat de taak opdraagt; `none`: de dienst heeft die taak niet. -/
@[artikel "8" 2, artikel "10" 2]
def Taak.onderdeel : Dienst → Taak → Option Char
  | .aivd, .onderzoekGevaar => some 'a'
  | .aivd, .veiligheidsonderzoeken => some 'b'
  | .aivd, .bevorderenMaatregelen => some 'c'
  | .aivd, .onderzoekAndereLanden => some 'd'
  | .aivd, .dreigingsanalyses => some 'e'
  | .aivd, .naslag => some 'f'
  | .mivd, .onderzoekKrijgsmachten => some 'a'
  | .mivd, .veiligheidsonderzoeken => some 'b'
  | .mivd, .onderzoekBeschermingKrijgsmacht => some 'c'
  | .mivd, .bevorderenMaatregelen => some 'd'
  | .mivd, .onderzoekAndereLanden => some 'e'
  | .mivd, .dreigingsanalyses => some 'f'
  | .mivd, .naslag => some 'g'
  | _, _ => none

vereist WetVeiligheidsonderzoeken voor Taak.onderdeel omdat "art. 8 lid 2 onder b en 10 lid 2 onder b"
vereist Politiewet2012 art "4" lid 3 voor Taak.onderdeel omdat "te bewaken personen bij de dreigingsanalyses"
vereist Politiewet2012 art "42" lid 1 voor Taak.onderdeel omdat "te bewaken personen bij de dreigingsanalyses"
vereist Politiewet2012 art "16" voor Taak.onderdeel omdat "aangewezen objecten en diensten bij de dreigingsanalyses"

/-- "de taken, bedoeld in artikel 8, tweede lid, onder a en d, onderscheidenlijk artikel 10, tweede lid, onder a, c en e".
Deze formule staat in art. 3, 5, 6, 27, 28 en 48. -/
@[artikel "3" 2, artikel "5" 4, artikel "6" 1, artikel "28" 1]
def onderzoekstaak (d : Dienst) (t : Taak) : Bool :=
  match d, t.onderdeel d with
  | .aivd, some c => c == 'a' || c == 'd'
  | .mivd, some c => c == 'a' || c == 'c' || c == 'e'
  | _, none => false

/-- De formule wijst voor beide diensten precies hun onderzoekstaken aan. Veiligheidsonderzoeken, dreigingsanalyses, naslag en het
bevorderen van maatregelen vallen erbuiten. -/
theorem onderzoekstaak_precies :
    Taak.alle.filter (onderzoekstaak .aivd) = [.onderzoekGevaar, .onderzoekAndereLanden] ∧
      Taak.alle.filter (onderzoekstaak .mivd) =
        [.onderzoekKrijgsmachten, .onderzoekBeschermingKrijgsmacht, .onderzoekAndereLanden] := by decide

/-- Art. 8 lid 1, aanhef lid 2 en 10: een activiteit hoort bij de dienst als zij onder een van zijn taken valt en het belang
van de nationale veiligheid dient. Voor de MIVD moeten onderzoek naar andere landen, dreigingsanalyses en naslag bovendien
militair relevant zijn. -/
@[artikel "8" 1, artikel "8" 2, artikel "10" 1, artikel "10" 2]
def binnenTaak (d : Dienst) (t : Taak) (belangNationaleVeiligheid militairRelevant : Bool) : Bool :=
  (t.onderdeel d).isSome && belangNationaleVeiligheid &&
    (d == .aivd || militairRelevant || ![Taak.onderzoekAndereLanden, .dreigingsanalyses, .naslag].contains t)

/-- **Overlap en gat.** Onderzoek naar een ander land zonder militaire relevantie kan alleen de AIVD doen; met militaire
relevantie kunnen beide diensten het. Vandaar de samenwerkingsplicht van art. 86. -/
theorem art10_andereLanden (m : Bool) :
    binnenTaak .aivd .onderzoekAndereLanden true m = true ∧ binnenTaak .mivd .onderzoekAndereLanden true m = m := by
  cases m <;> decide

/-! ## Art. 9 en 11: dreigingsanalyses -/

/-- Art. 9 lid 1 en 11 lid 1: van wie de gegevens komen waarmee een analyse begint. -/
@[artikel "9" 1, artikel "11" 1]
inductive Analysebron where
  | persoonZelf | belangenbehartigerPersoon | belangenbehartigerObjectOfDienst | dienst | politie | openbaarMinisterie | ander
  deriving DecidableEq, Repr

/-- Art. 9 lid 2 en 11 lid 2: zelf gegevens verzamelen mag pas als verstrekte gegevens van lid 1 dat noodzakelijk maken. -/
@[artikel "9" 1, artikel "9" 2, artikel "11" 1, artikel "11" 2]
def analyseVerzamelenBevoegd (bron : Analysebron) (maaktNoodzakelijk : Bool) : Bool := bron != .ander && maaktNoodzakelijk

/-- **Voor een dreigingsanalyse begint een dienst nooit uit zichzelf te verzamelen.** Eerst moet er een signaal zijn van wie
lid 1 noemt, bijvoorbeeld de bedreigde zelf of de politie. -/
theorem art9_nietUitZichzelf (b : Analysebron) (n : Bool) :
    analyseVerzamelenBevoegd b n = true ↔ (b ≠ .ander ∧ n = true) := by cases b <;> cases n <;> decide

/-- Art. 8 lid 2 onder e en 10 lid 2 onder f: de analyse wordt gevraagd door deze twee ministers samen. -/
@[artikel "8" 2, artikel "10" 2]
def dreigingsanalyseVerzocht (verzoekers : List Minister) : Bool :=
  verzoekers.contains .binnenlandseZaken && verzoekers.contains .veiligheidEnJustitie

/-- De MIVD maakt de analyse ook op verzoek van de ministers van BZK en V&J, en niet op verzoek van haar eigen minister. Art.
19 lid 2 onder i kent daarnaast een analyse "in opdracht van onze minister van Defensie"; die staat niet in de takenlijst van
art. 10 lid 2. -/
theorem art10_f_nietDefensie : dreigingsanalyseVerzocht [Dienst.mivd.minister] = false := by decide

/-! ## Art. 3, 5 en 6: overleg en geïntegreerde aanwijzing -/

/-- Art. 3: wie aan het overleg deelneemt. `belangGenodigden` zijn andere ministers van wie de deelname gelet op hun belangen
noodzakelijk is (lid 3). BZ en V&J doen mee zodra het over de onderzoekstaken gaat (lid 2). -/
@[artikel "3" 1, artikel "3" 2, artikel "3" 3]
def art3_deelnemers (overOnderzoekstaken : Bool) (belangGenodigden : List Minister) : List Minister :=
  betrokkenMinisters ++ (if overOnderzoekstaken then [.buitenlandseZaken, .veiligheidEnJustitie] else []) ++ belangGenodigden

/-- Art. 5 lid 4 onder c: overleg over de voortgang, ten minste eenmaal per vier maanden. De lijst bevat de dagen van
overleg, oplopend. -/
@[artikel "5" 4]
def art5_lid4_overlegOpTijd : List Dag → Bool
  | a :: b :: rest => decide (b ≤ Kalender.maandenLater a 4) && art5_lid4_overlegOpTijd (b :: rest)
  | _ => true

/-- Een vaststelling of aanpassing van de geïntegreerde aanwijzing (art. 6). -/
@[artikel "6"]
structure Aanwijzing where
  vastgesteldDoor : List Minister
  /-- Lid 3: met wie vooraf is overlegd. -/
  overlegMet : List Minister
  vastgesteldOp : Dag
  deriving DecidableEq, Repr

/-- Art. 6 lid 1 en 3: vastgesteld door de betrokken ministers samen, na overleg met BZ en V&J. -/
@[artikel "6" 1, artikel "6" 3]
def Aanwijzing.geldig (a : Aanwijzing) : Bool :=
  betrokkenMinisters.all (a.vastgesteldDoor.contains ·) &&
    [Minister.buitenlandseZaken, .veiligheidEnJustitie].all (a.overlegMet.contains ·)

/-- Art. 6 lid 1: de looptijd is vier jaar. -/
@[artikel "6" 1]
def Aanwijzing.looptOp (a : Aanwijzing) (dag : Dag) : Bool :=
  decide (a.vastgesteldOp ≤ dag) && decide (dag < (Termijn.jaren 4).eind a.vastgesteldOp)

/-- Art. 6 lid 2: jaarlijks bezien of aanpassing nodig is; dit zijn de uiterste dagen binnen de looptijd. -/
@[artikel "6" 2]
def Aanwijzing.herzieningen (a : Aanwijzing) : List Dag := [1, 2, 3].map (Kalender.jarenLater a.vastgesteldOp ·)

/-- De deelnemers aan het overleg van art. 3 lid 2 zijn samen genoeg voor een geldige aanwijzing. Zonder BZ en V&J kan het
niet, ook al beslissen die niet mee. -/
theorem art6_overlegGenoeg (dag : Dag) :
    (Aanwijzing.mk betrokkenMinisters (art3_deelnemers true []) dag).geldig = true ∧
      (Aanwijzing.mk betrokkenMinisters (art3_deelnemers false []) dag).geldig = false := ⟨rfl, rfl⟩

/-- Een aanwijzing van 1 mei 2018 geldt tot en met 30 april 2022 en wordt elk jaar binnen haar looptijd bezien. -/
theorem art6_looptijd :
    let a : Aanwijzing := ⟨betrokkenMinisters, art3_deelnemers true [], Datum.nr ⟨2018, 5, 1⟩⟩
    a.looptOp (Datum.nr ⟨2022, 4, 30⟩) = true ∧ a.looptOp (Datum.nr ⟨2022, 5, 1⟩) = false ∧
      a.herzieningen.all a.looptOp = true := by decide +kernel

/-- Vier maanden tussen twee overleggen mag, een dag meer niet. -/
theorem art5_lid4_grens :
    art5_lid4_overlegOpTijd [Datum.nr ⟨2024, 1, 15⟩, Datum.nr ⟨2024, 5, 15⟩] = true ∧
      art5_lid4_overlegOpTijd [Datum.nr ⟨2024, 1, 15⟩, Datum.nr ⟨2024, 5, 16⟩] = false := by decide +kernel

/-! ## Art. 12: openbaar jaarverslag -/

/-- Art. 12 lid 3: gegevens die uit openbare stukken wegblijven. Art. 113, 131 en 132 verwijzen hiernaar. -/
@[artikel "12" 3]
inductive Afgeschermd where
  | middelenInConcreteZaak | geheimeBronnen | actueelKennisniveau
  deriving DecidableEq, Repr

/-- Aan wie een mededeling wordt gedaan. -/
inductive Openbaarheid where
  | openbaar | vertrouwelijkAanKamer
  deriving DecidableEq, Repr

/-- Art. 12 lid 3–5: afgeschermde gegevens nooit openbaar, wel vertrouwelijk aan een of beide Kamers. `none`: de gegevens
zijn niet afgeschermd. -/
@[artikel "12" 3, artikel "12" 4, artikel "12" 5]
def art12_magMeedelen (g : Option Afgeschermd) (o : Openbaarheid) : Bool := g.isNone || o == .vertrouwelijkAanKamer

/-- Art. 12 lid 1 en 132 lid 1: "jaarlijks voor 1 mei" over het voorgaande kalenderjaar. -/
@[artikel "12" 1, artikel "132" 1]
def jaarverslagOpTijd (overJaar : Nat) (uitgebracht : Datum) : Bool := decide (uitgebracht.nr < Datum.nr ⟨overJaar + 1, 5, 1⟩)

/-- Een jaarverslag van de diensten. -/
@[artikel "12"]
structure Jaarverslag where
  overJaar : Nat
  uitgebracht : Datum
  /-- Lid 2 onder a: de aandachtsgebieden van het afgelopen jaar. -/
  gebiedenAfgelopenJaar : Bool
  /-- Lid 2 onder b: die van het lopende jaar. -/
  gebiedenLopendJaar : Bool
  afgeschermdeGegevens : List Afgeschermd := []
  deriving DecidableEq, Repr

@[artikel "12" 1, artikel "12" 2, artikel "12" 3]
def Jaarverslag.inOrde (j : Jaarverslag) : Bool :=
  jaarverslagOpTijd j.overJaar j.uitgebracht && j.gebiedenAfgelopenJaar && j.gebiedenLopendJaar &&
    j.afgeschermdeGegevens.all fun g => art12_magMeedelen (some g) .openbaar

/-- Wie een geheim middel in het openbare verslag noemt, overtreedt lid 3; vertrouwelijk melden mag altijd. -/
theorem art12_afgeschermd (j : Jaarverslag) (h : j.inOrde = true) (g : Option Afgeschermd) :
    j.afgeschermdeGegevens = [] ∧ art12_magMeedelen g .vertrouwelijkAanKamer = true := by
  simp only [Jaarverslag.inOrde, Bool.and_eq_true] at h
  refine ⟨?_, by simp [art12_magMeedelen]⟩
  cases hl : j.afgeschermdeGegevens with
  | nil => rfl
  | cons a l => rw [hl] at h; simp [art12_magMeedelen] at h

/-- 30 april is op tijd, 1 mei te laat. -/
theorem art12_eenMei : jaarverslagOpTijd 2023 ⟨2024, 4, 30⟩ = true ∧ jaarverslagOpTijd 2023 ⟨2024, 5, 1⟩ = false := by
  decide +kernel

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
