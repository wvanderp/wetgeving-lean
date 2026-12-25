import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Bevoegdheden

/-!
# Wiv 2017: mag de bevoegdheid worden ingezet? (art. 26, 28–32, 36 en 37)

Bron: zie `H01/Begrippen.lean`.

`Inzet.toegestaan` brengt samen wat over de wet verspreid staat: het doel (art. 28), noodzaak en evenredigheid (art. 26), wie
toestemming gaf en voor hoe lang (art. 29 en 30 en de regel per bevoegdheid) en het oordeel van de toetsingscommissie (art.
36 en 37).

Interpretatiekeuzes:

* **Art. 30 komt bovenop de gewone regel.** Lid 2 en 3 zeggen dat inzet jegens een journalist of advocaat "slechts is
  toegestaan, indien" de rechtbank toestemming gaf. We lezen dat als een extra eis: de gewone toestemming en de toets blijven
  nodig. In de andere lezing vervangt de rechtbank beide.
* **De toetsingscommissie toetst ook bij art. 28 lid 2.** Voor ondersteunende inzet beslist volgens art. 30 lid 1 altijd de
  minister. Art. 32 noemt art. 30 niet, maar bijvoorbeeld wel art. 47 lid 2, dat voor elke tap toestemming van de minister
  eist. In de andere lezing berust die toestemming alleen op art. 30 lid 1 en vervalt de toets; `art30_lid1_lezingen` laat
  het verschil zien. De memorie van toelichting is voor deze keuzes niet nagezocht.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-! ## Waarvoor (art. 28) -/

/-- Art. 28: waarvoor een bevoegdheid wordt ingezet. -/
@[artikel "28" 1, artikel "28" 2]
inductive Grond where
  /-- Lid 1: een taak van de dienst. -/
  | taak (t : Taak)
  /-- Lid 2 onder a: is iemand die voor de dienst werkt extra beveiliging nodig? -/
  | veiligheidEigenPersoon
  /-- Lid 2 onder b: is een menselijke bron betrouwbaar? -/
  | betrouwbaarheidBron
  deriving DecidableEq, Repr

/-- Art. 28 lid 2: ter ondersteuning van een goede taakuitvoering. -/
@[artikel "28" 2]
def Grond.ondersteunend : Grond → Bool
  | .taak _ => false
  | _ => true

/-- Art. 28 en 71: mag de bevoegdheid voor dit doel? De beperking geldt voor § 3.2.5 en hoofdstuk 4. Open bronnen (art. 38)
staan in § 3.2.3 en zijn dus voor elke taak te gebruiken. -/
@[artikel "28" 1, artikel "28" 2, artikel "71"]
def art28_doelToegestaan (d : Dienst) (b : Bevoegdheid) : Grond → Bool
  | .taak t => (t.onderdeel d).isSome && (b.paragraaf == .openBronnen || onderzoekstaak d t)
  | _ => true

/-- **Voor een veiligheidsonderzoek mag een dienst niet tappen, wel stelselmatig op internet zoeken.** Hetzelfde geldt voor
dreigingsanalyses en naslag. -/
theorem art28_veiligheidsonderzoek (d : Dienst) (t : Taak) (h : t ∈ [Taak.veiligheidsonderzoeken, .dreigingsanalyses, .naslag]) :
    art28_doelToegestaan d .openBronnen (.taak t) = true ∧
      ∀ b ∈ Bevoegdheid.alle, art28_doelToegestaan d b (.taak t) = true → b = .openBronnen := by
  revert t; cases d <;> decide

/-! ## Tegen wie (art. 30) -/

/-- Tegen wie de inzet zich richt, voor zover art. 30 dat onderscheidt. -/
@[artikel "30" 2, artikel "30" 3]
inductive Doelwit where
  | gewoon
  /-- `bron`: de inzet kan gegevens opleveren over wie de journalist gegevens gaf om openbaar te maken. -/
  | journalist (bron : Bool)
  /-- `vertrouwelijk`: de inzet kan vertrouwelijke communicatie met een cliënt opleveren. -/
  | advocaat (vertrouwelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 30 lid 2 en 3: is het beroepsgeheim in het geding? -/
@[artikel "30" 2, artikel "30" 3]
def Doelwit.beschermd : Doelwit → Bool
  | .gewoon => false
  | .journalist b | .advocaat b => b

/-- Een voorgenomen inzet. -/
structure Inzet where
  dienst : Dienst
  bevoegdheid : Bevoegdheid
  grond : Grond
  doelwit : Doelwit := .gewoon
  deriving DecidableEq, Repr

/-- Eén vereiste toestemming: wie haar mag geven en hoe lang zij ten hoogste geldt. -/
structure Eis where
  door : List Verlener
  geldigheid : Geldigheid
  deriving DecidableEq, Repr

/-- Art. 30: de termijn van vier weken. -/
@[artikel "30" 1, artikel "30" 2, artikel "30" 3]
def vierWeken : Geldigheid := .termijn (.weken 4)

/-- Art. 30 lid 2 en 3: heeft deze inzet toestemming van de rechtbank nodig wegens het beroepsgeheim? Alleen voor
bevoegdheden van § 3.2.5. -/
@[artikel "30" 2, artikel "30" 3]
def Inzet.rechtbankWegensGeheim (i : Inzet) : Bool := i.bevoegdheid.paragraaf == .bijzonder && i.doelwit.beschermd

/-- De gewone toestemming. Bij ondersteunende inzet van een bevoegdheid uit § 3.2.5 beslist de minister, voor vier weken
(art. 30 lid 1). Een last voor brieven blijft ook dan van de rechtbank: art. 44 is de bijzondere regel. -/
@[artikel "29" 1, artikel "30" 1]
def Inzet.basiseis (i : Inzet) : Eis :=
  if i.grond.ondersteunend && i.bevoegdheid.paragraaf == .bijzonder then
    ⟨if i.bevoegdheid == .brievenOpenen then [.rechtbankDenHaag] else [.minister], vierWeken⟩
  else ⟨i.bevoegdheid.verleners, i.bevoegdheid.geldigheid⟩

/-- Alle toestemmingen die de inzet nodig heeft (art. 29 en 30). -/
@[artikel "29" 1, artikel "30" 1, artikel "30" 2, artikel "30" 3]
def Inzet.eisen (i : Inzet) : List Eis :=
  i.basiseis :: (if i.rechtbankWegensGeheim then [⟨[.rechtbankDenHaag], vierWeken⟩] else [])

/-- **Bescherming van de journalistieke bron geldt voor elke bevoegdheid van § 3.2.5**, ook voor verkeersgegevens en de naam
bij een nummer, waarvoor anders het hoofd of een ambtenaar genoeg is. -/
theorem art30_bronbescherming (d : Dienst) (b : Bevoegdheid) (g : Grond) (h : b.paragraaf = .bijzonder) :
    (Inzet.mk d b g (.journalist true)).eisen.any (·.door == [.rechtbankDenHaag]) = true ∧
      (Inzet.mk d .verkeersgegevens (.taak .onderzoekGevaar) .gewoon).eisen.any (·.door == [.rechtbankDenHaag]) = false := by
  refine ⟨?_, by cases d <;> decide⟩
  simp [Inzet.eisen, Inzet.rechtbankWegensGeheim, h, Doelwit.beschermd]

/-- **Buiten § 3.2.5 geldt art. 30 niet.** Art. 71 verklaart voor hoofdstuk 4 alleen art. 28, 29 en 31 van toepassing. Voor
een maatregel tegen een journalist, of het stelselmatig volgen van zijn openbare berichten, is de rechtbank dus niet nodig,
ook niet als zijn bron in beeld kan komen. -/
theorem art30_nietBuitenParagraaf (d : Dienst) (b : Bevoegdheid) (g : Grond) (w : Doelwit) (h : b.paragraaf ≠ .bijzonder) :
    (Inzet.mk d b g w).eisen = [⟨doorgemandateerd, b.geldigheid⟩] := by
  cases b <;> simp_all [Bevoegdheid.paragraaf, Inzet.eisen, Inzet.basiseis, Inzet.rechtbankWegensGeheim, Bevoegdheid.verleners]

/-- Ondersteunende inzet is strenger: observeren kan dan niet door een ambtenaar worden toegestaan, en een agent niet voor
een jaar maar voor vier weken. -/
theorem art30_lid1_strenger (d : Dienst) :
    (Inzet.mk d .observeren .betrouwbaarheidBron .gewoon).basiseis = ⟨[.minister], vierWeken⟩ ∧
      (Inzet.mk d .agent .betrouwbaarheidBron .gewoon).basiseis = ⟨[.minister], vierWeken⟩ ∧
      (Inzet.mk d .agent (.taak .onderzoekAndereLanden) .gewoon).basiseis = ⟨doorgemandateerd, .termijn (.jaren 1)⟩ := by
  cases d <;> decide

/-! ## Toestemming geven en laten toetsen -/

/-- Een gegeven toestemming voor `[vanaf, tot)`. -/
structure Toestemming where
  door : Verlener
  vanaf : Dag
  tot : Dag
  deriving DecidableEq, Repr

/-- Art. 29 lid 1: de periode is niet langer dan de wet toestaat. Bij art. 72 lid 3 en 56 is er geen vaste grens. -/
@[artikel "29" 1]
def Geldigheid.nietTeLang (g : Geldigheid) (t : Toestemming) : Bool :=
  match g with
  | .termijn d => decide (t.tot ≤ d.eind t.vanaf)
  | _ => true

/-- Dekt deze toestemming de eis op deze dag? -/
@[artikel "29" 1]
def Eis.gedekt (e : Eis) (t : Toestemming) (dag : Dag) : Bool :=
  e.door.contains t.door && e.geldigheid.nietTeLang t && decide (t.vanaf ≤ dag) && decide (dag < t.tot)

/-- Hoe het met de toets staat (art. 36 en 37). -/
@[artikel "36" 2, artikel "37" 1]
inductive Toets where
  /-- Nog geen oordeel. `onverwijldeSpoed`: art. 36 lid 2 kan niet worden afgewacht (art. 37 lid 1). -/
  | geenOordeel (onverwijldeSpoed : Bool)
  | rechtmatig
  | onrechtmatig
  deriving DecidableEq, Repr

/-- Art. 36 lid 2 en 3 en 37 lid 1 en 3: mag er op grond van de toets worden begonnen of doorgegaan? -/
@[artikel "36" 2, artikel "36" 3, artikel "37" 1, artikel "37" 3]
def Toets.laatToe : Toets → Bool
  | .geenOordeel spoed => spoed
  | .rechtmatig => true
  | .onrechtmatig => false

/-- Art. 26: de open normen bij elke bevoegdheid. -/
@[artikel "26"]
structure Proportionaliteit where
  /-- Lid 1: van de beschikbare bevoegdheden geeft deze het minste nadeel. -/
  minsteNadeel : Bool
  /-- Lid 2: het nadeel is niet onevenredig. -/
  nadeelNietOnevenredig : Bool
  /-- Lid 3: evenredig aan het doel. -/
  evenredigAanDoel : Bool
  /-- Lid 4: het doel is al bereikt. -/
  doelBereikt : Bool
  /-- Lid 4: een minder ingrijpende bevoegdheid volstaat inmiddels. -/
  lichterVolstaat : Bool
  /-- Lid 5. -/
  zoGerichtMogelijk : Bool
  deriving DecidableEq, Repr

@[artikel "26" 1, artikel "26" 2, artikel "26" 3, artikel "26" 4, artikel "26" 5]
def Proportionaliteit.inOrde (p : Proportionaliteit) : Bool :=
  p.minsteNadeel && p.nadeelNietOnevenredig && p.evenredigAanDoel && !p.doelBereikt && !p.lichterVolstaat && p.zoGerichtMogelijk

/-- Een dossier over een inzet. -/
structure Dossier where
  /-- Art. 28: noodzakelijk voor het doel. -/
  noodzakelijk : Bool
  proportionaliteit : Proportionaliteit
  toestemmingen : List Toestemming
  toets : Toets
  deriving DecidableEq, Repr

/-- **Mag de bevoegdheid op deze dag worden uitgeoefend?** -/
@[artikel "26", artikel "28", artikel "29" 1, artikel "30", artikel "32" 2, artikel "36" 2, artikel "37" 1]
def Inzet.toegestaan (i : Inzet) (x : Dossier) (dag : Dag) : Bool :=
  art28_doelToegestaan i.dienst i.bevoegdheid i.grond && x.noodzakelijk && x.proportionaliteit.inOrde &&
    i.eisen.all (fun e => x.toestemmingen.any (e.gedekt · dag)) && (!i.bevoegdheid.getoetst || x.toets.laatToe)

/-- **Het oordeel is bindend** (art. 32 lid 2): vindt de commissie de toestemming onrechtmatig, dan mag de inzet niet, wat de
minister ook besloot en hoe dringend het ook is. -/
theorem art32_bindend (i : Inzet) (x : Dossier) (dag : Dag) (h : i.bevoegdheid.getoetst = true) (ht : x.toets = .onrechtmatig) :
    i.toegestaan x dag = false := by simp [Inzet.toegestaan, h, ht, Toets.laatToe]

/-- Zonder oordeel mag het alleen bij onverwijlde spoed (art. 37 lid 1). -/
theorem art37_alleenSpoed (i : Inzet) (x : Dossier) (dag : Dag) (h : i.bevoegdheid.getoetst = true) (ht
    : x.toets = .geenOordeel false) :
    i.toegestaan x dag = false := by simp [Inzet.toegestaan, h, ht, Toets.laatToe]

/-- Zodra het doel is bereikt, moet de inzet onmiddellijk stoppen, ook al loopt de toestemming door (art. 26 lid 4). -/
theorem art26_lid4_staken (i : Inzet) (x : Dossier) (dag : Dag) (h : x.proportionaliteit.doelBereikt = true) :
    i.toegestaan x dag = false := by simp [Inzet.toegestaan, Proportionaliteit.inOrde, h]

/-- **Spoed vervangt de rechtbank niet.** Art. 37 kent alleen een spoedregeling voor de toetsingscommissie. Kan een bron van
een journalist in beeld komen, dan mag er zonder toestemming van de rechtbank niets, hoe dringend het ook is. -/
theorem spoed_nietBijRechtbank (i : Inzet) (x : Dossier) (dag : Dag) (h : i.rechtbankWegensGeheim = true)
    (hr : x.toestemmingen.all (·.door != .rechtbankDenHaag) = true) : i.toegestaan x dag = false := by
  have : (x.toestemmingen.any ((Eis.mk [.rechtbankDenHaag] vierWeken).gedekt · dag)) = false := by
    rw [List.any_eq_false]
    intro t ht
    have := List.all_eq_true.mp hr t ht
    simp only [bne_iff_ne, ne_eq] at this
    simp [Eis.gedekt, this]
  simp [Inzet.toegestaan, Inzet.eisen, h, this]

/-- Hetzelfde voor brieven: ook met spoed is een last nodig. -/
theorem spoed_nietBijBrieven (d : Dienst) (g : Grond) (w : Doelwit) (x : Dossier) (dag : Dag)
    (hr : x.toestemmingen.all (·.door != .rechtbankDenHaag) = true) :
    (Inzet.mk d .brievenOpenen g w).toegestaan x dag = false := by
  have (e : Geldigheid) : (x.toestemmingen.any ((Eis.mk [.rechtbankDenHaag] e).gedekt · dag)) = false := by
    rw [List.any_eq_false]
    intro t ht
    have := List.all_eq_true.mp hr t ht
    simp only [bne_iff_ne, ne_eq] at this
    simp [Eis.gedekt, this]
  cases g <;> simp [Inzet.toegestaan, Inzet.eisen, Inzet.basiseis, Grond.ondersteunend, Bevoegdheid.paragraaf,
    Bevoegdheid.verleners, this]

/-- Art. 32 letterlijk gelezen bij ondersteunende inzet: de toestemming berust op art. 30 lid 1, en dat lid staat niet op de
lijst. -/
@[artikel "30" 1, artikel "32" 2]
def Inzet.getoetstLetterlijk (i : Inzet) : Bool :=
  if i.grond.ondersteunend && i.bevoegdheid.paragraaf == .bijzonder then
    art32_lid2_toestemmingen.contains (30, 1) else i.bevoegdheid.getoetst

/-- De lezingen verschillen precies als een getoetste bevoegdheid ondersteunend wordt ingezet, dus tegen een eigen medewerker
of een menselijke bron. De commissie van toezicht hoort daar wel meteen van (art. 30 lid 1, slot). -/
theorem art30_lid1_lezingen (i : Inzet) :
    i.getoetstLetterlijk ≠ i.bevoegdheid.getoetst ↔ i.grond.ondersteunend = true ∧ i.bevoegdheid.getoetst = true := by
  obtain ⟨d, b, g, w⟩ := i
  cases g <;> cases b <;> simp [Inzet.getoetstLetterlijk, Grond.ondersteunend, Bevoegdheid.paragraaf, Bevoegdheid.getoetst,
    Bevoegdheid.toestemmingslid, art32_lid2_toestemmingen]

/-- Wanneer de commissie van toezicht terstond van een toestemming hoort (art. 30 lid 1). -/
@[artikel "30" 1]
def Inzet.meldenAanToezicht (i : Inzet) : Bool := i.grond.ondersteunend && i.bevoegdheid.paragraaf == .bijzonder

/-- In de letterlijke lezing vult de melding het gat: wat niet meer wordt getoetst, wordt gemeld. -/
theorem art30_lid1_gemeldOfGetoetst (i : Inzet) (h : i.bevoegdheid.getoetst = true) :
    i.meldenAanToezicht = !i.getoetstLetterlijk := by
  obtain ⟨d, b, g, w⟩ := i
  cases g <;> cases b <;> simp [Inzet.getoetstLetterlijk, Inzet.meldenAanToezicht, Grond.ondersteunend, Bevoegdheid.paragraaf,
    Bevoegdheid.getoetst, Bevoegdheid.toestemmingslid, art32_lid2_toestemmingen] at h ⊢

/-! ## Gevolgen van het oordeel (art. 36 en 37) -/

/-- Wat er met de toestemming en de al verzamelde gegevens gebeurt. -/
@[artikel "36" 3, artikel "37" 3, artikel "37" 4]
inductive Gevolg where
  | geen
  /-- De toestemming vervalt van rechtswege; er is nog niets verzameld. -/
  | toestemmingVervalt
  /-- De toestemming vervalt en de gegevens worden terstond vernietigd. -/
  | vervaltEnVernietigen
  /-- De toestemming blijft, maar de commissie bepaalt wat er met de eerder verzamelde gegevens gebeurt. -/
  | commissieBepaalt
  deriving DecidableEq, Repr

/-- Art. 36 lid 3 en 37 lid 3 en 4. `spoedTerecht` telt alleen als met spoed is begonnen. -/
@[artikel "36" 3, artikel "37" 2, artikel "37" 3, artikel "37" 4]
def gevolgOordeel (rechtmatig metSpoedBegonnen spoedTerecht : Bool) : Gevolg :=
  match rechtmatig, metSpoedBegonnen with
  | true, true => if spoedTerecht then .geen else .commissieBepaalt
  | true, false => .geen
  | false, true => .vervaltEnVernietigen
  | false, false => .toestemmingVervalt

/-- Wie ten onrechte haast maakte maar rechtmatig toestemming had, verliest de gegevens niet vanzelf; wie onrechtmatig
toestemming had, altijd. -/
theorem art37_gevolg (s : Bool) :
    gevolgOordeel false true s = .vervaltEnVernietigen ∧ gevolgOordeel true true false = .commissieBepaalt ∧
      (gevolgOordeel true true s = .geen ↔ s = true) := by cases s <;> decide

/-! ## Het verzoek (art. 29 lid 2) en aantekening (art. 31) -/

/-- Art. 29 lid 2: wat in elk verzoek om (verlenging van) toestemming moet staan. -/
@[artikel "29" 2]
structure Verzoek where
  /-- De onderdelen die in het verzoek staan, als letters a–j. -/
  onderdelen : List Char
  /-- De eis van de persoon of organisatie (b) is van toepassing. -/
  persoonOfOrganisatie : Bool := true
  journalistOfAdvocaat : Bool := false
  verlenging : Bool := false
  deriving DecidableEq, Repr

/-- Art. 29 lid 2: de onderdelen die dit verzoek nodig heeft. -/
@[artikel "29" 2]
def Verzoek.nodig (v : Verzoek) : List Char :=
  ['a', 'd', 'e', 'f', 'h', 'i', 'j'] ++ (if v.persoonOfOrganisatie then ['b'] else []) ++
    (if v.journalistOfAdvocaat then ['c'] else []) ++ (if v.verlenging then ['g'] else [])

/-- Art. 29 lid 2, met de extra gegevens die een bevoegdheid zelf vraagt (`extra`, bijvoorbeeld art. 40 lid 4). -/
@[artikel "29" 2]
def Verzoek.volledig (v : Verzoek) (extra : List Bool := []) : Bool := v.nodig.all (v.onderdelen.contains ·) && extra.all id

/-- Een verlenging die de behaalde resultaten niet noemt (g), is onvolledig. -/
theorem art29_lid2_resultaten (v : Verzoek) (e : List Bool) (h : v.verlenging = true) (hg : v.onderdelen.contains 'g' = false) :
    v.volledig e = false := by
  have hn : 'g' ∈ v.nodig := by simp [Verzoek.nodig, h]
  simp only [Verzoek.volledig, Bool.and_eq_false_iff]
  exact .inl (by rw [List.all_eq_false]; exact ⟨'g', hn, by rw [hg]; decide⟩)

/-- Art. 31, 70 en 90 lid 6: van elke uitoefening, verstrekking van persoonsgegevens en verzoek aan een buitenlandse dienst
wordt aantekening gehouden. -/
@[artikel "31", artikel "70", artikel "90" 6]
def aantekeningGehouden (gebeurd aangetekend : Bool) : Bool := !gebeurd || aangetekend

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
