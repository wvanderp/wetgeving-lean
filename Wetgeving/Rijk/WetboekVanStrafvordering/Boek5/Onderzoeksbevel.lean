import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Aanhouding
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek5.Rechtshulp

/-!
# Wetboek van Strafvordering, Boek 5, titel 4: het Europees onderzoeksbevel (art. 5.4.1–5.4.31)

Bron: BWBR0001903, toestand van 1 juli 2026. Tijden in dagen, tenzij uren zijn genoemd.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 5.4.1 en 5.4.21 lid 1: tussen welke landen: lidstaten zonder Denemarken en Ierland. Niet voor een gemeenschappelijk onderzoeksteam. -/
@[artikel "5.4.1" 1, artikel "5.4.1" 2, artikel "5.4.1" 3, artikel "5.4.1" 4, artikel "5.4.21" 1]
def art5_4_1_mogelijk (lidstaat denemarkenOfIerland voorOnderzoeksteam rechterlijkeAutoriteit : Bool) : Bool :=
  lidstaat && !denemarkenOfIerland && !voorOnderzoeksteam && rechterlijkeAutoriteit

/-! ## Erkennen of weigeren (art. 5.4.2–5.4.4) -/

/-- Art. 5.4.2 lid 1, 3 en 6: de officier erkent en voert uit; een andere ontvanger stuurt door. Lid 2: ontvangstbevestiging binnen een week. -/
@[artikel "5.4.2" 1, artikel "5.4.2" 2, artikel "5.4.2" 3, artikel "5.4.2" 6]
def art5_4_2_bevestigenTot (ontvangst : Dag) : Dag := ontvangst + 7

/-- Art. 5.4.2 lid 4 en 5: beslissen binnen dertig dagen, bij uitzondering dertig dagen langer. -/
@[artikel "5.4.2" 4, artikel "5.4.2" 5]
def art5_4_2_beslissenTot (ontvangst : Dag) (verlengd : Bool) : Dag := ontvangst + 30 + if verlengd then 30 else 0

/-- Art. 5.4.5 lid 5: uitvoeren binnen negentig dagen na de beslissing. -/
@[artikel "5.4.5" 5]
def art5_4_5_uitvoerenTot (beslissing : Dag) : Dag := beslissing + 90

/-- **Van bevel tot uitvoering hoogstens honderdvijftig dagen**, al is ook die laatste termijn nog te overleggen (art. 5.4.5 lid 6). -/
theorem art5_4_5_totaal (o b : Nat) (v : Bool) (h : b ≤ art5_4_2_beslissenTot o v) : art5_4_5_uitvoerenTot b ≤ (o + 150 : Nat) := by
  have h1 : (art5_4_2_beslissenTot o v : Nat) ≤ o + 60 := by
    cases v
    · show o + 30 + 0 ≤ o + 60; omega
    · show o + 30 + 30 ≤ o + 60; omega
  have h2 : b ≤ o + 60 := Nat.le_trans h h1
  show b + 90 ≤ o + 150
  omega

/-- De inhoud van het bevel (art. 5.4.3). -/
@[artikel "5.4.3" 1, artikel "5.4.3" 2, artikel "5.4.22" 2]
structure OnderzoeksbevelInhoud where
  /-- a -/ autoriteit : Bool
  /-- b -/ onderwerpEnReden : Bool
  /-- c -/ betrokkene : Bool
  /-- d -/ feitEnKwalificatie : Bool
  /-- e -/ bevoegdheid : Bool
  /-- Nederlands of Engels. -/
  taal : Bool
  deriving DecidableEq, Repr

/-- Art. 5.4.3: is het bevel vatbaar voor erkenning? Bij een onbevoegde afzender gaat het terug, bij een onvolledig formulier volgt bericht. -/
@[artikel "5.4.3" 1, artikel "5.4.3" 2, artikel "5.4.3" 3, artikel "5.4.3" 4, artikel "5.4.3" 6]
def OnderzoeksbevelInhoud.vatbaar (i : OnderzoeksbevelInhoud) (bevoegdeAfzender : Bool) : Bool :=
  i.autoriteit && i.onderwerpEnReden && i.betrokkene && i.feitEnKwalificatie && i.bevoegdheid && i.taal && bevoegdeAfzender

/-- Art. 5.4.3 lid 5: ook bij twijfel over noodzaak of evenredigheid mag de officier alleen overleggen, niet weigeren. -/
@[artikel "5.4.3" 5]
def art5_4_3_overleg (twijfelNoodzaak twijfelEigenRecht : Bool) : Bool := twijfelNoodzaak || twijfelEigenRecht

/-- Wat voor de weigering telt (art. 5.4.4). -/
@[artikel "5.4.4" 1, artikel "5.4.4" 2]
structure Bevelsbeoordeling where
  /-- Lid 1 a: voorrecht, immuniteit, verschoningsrecht of persvrijheid. -/
  voorrechtOfPersvrijheid : Bool := false
  /-- Lid 1 b -/ nationaleVeiligheid : Bool := false
  /-- Lid 1 c: een bestuurlijke procedure waarin de bevoegdheid hier niet mag. -/ bestuurlijkNietToegestaan : Bool := false
  /-- Lid 1 d -/ neBisInIdem : Bool := false
  /-- Lid 1 e: deels in Nederland gepleegd en hier niet strafbaar. -/ hierGepleegdNietStrafbaar : Bool := false
  /-- Lid 1 f -/ strijdGrondrechten : Bool := false
  /-- Lid 2 a -/ strafbaarInNederland : Bool := true
  /-- Lid 2 a: vermeld in bijlage D en daar minstens drie jaar op gesteld. -/ lijstfeitDrieJaar : Bool := false
  /-- Lid 2 b: de bevoegdheid geldt hier alleen voor andere of zwaardere feiten. -/ bevoegdheidNietVoorFeit : Bool := false
  /-- Art. 5.4.7 lid 3: een bevel dat altijd wordt uitgevoerd. -/ altijdUitvoeren : Bool := false
  deriving DecidableEq, Repr

/-- **Art. 5.4.4: moet de officier weigeren?** De gronden van lid 2 vervallen bij de bevoegdheden die altijd worden uitgevoerd (lid 3). -/
@[artikel "5.4.4" 1, artikel "5.4.4" 2, artikel "5.4.4" 3]
def Bevelsbeoordeling.weigeren (b : Bevelsbeoordeling) : Bool :=
  b.voorrechtOfPersvrijheid || b.nationaleVeiligheid || b.bestuurlijkNietToegestaan || b.neBisInIdem || b.hierGepleegdNietStrafbaar ||
    b.strijdGrondrechten || (!b.altijdUitvoeren && ((!b.strafbaarInNederland && !b.lijstfeitDrieJaar) || b.bevoegdheidNietVoorFeit))

/-- **Een Nederlandse getuige moet worden gehoord over iets dat hier geen strafbaar feit is.** Horen valt onder art. 5.4.7 lid 3 onder c, en dan geldt de
eis van dubbele strafbaarheid niet. -/
theorem art5_4_4_getuige : ({ strafbaarInNederland := false, altijdUitvoeren := true } : Bevelsbeoordeling).weigeren = false ∧
    ({ strafbaarInNederland := false } : Bevelsbeoordeling).weigeren = true := by decide

/-- Art. 5.4.4 lid 4–6: een andere belastingsoort is geen weigeringsgrond; een Nederlands voorrecht wordt zo mogelijk opgeheven; weigering wordt
onmiddellijk gemeld. -/
@[artikel "5.4.4" 4, artikel "5.4.4" 5, artikel "5.4.4" 6]
def art5_4_4_belastingGeenGrond : Bool := true

/-! ## Uitvoeren (art. 5.4.5–5.4.12) -/

/-- Art. 5.4.5 lid 1–4, 6 en 7: met dezelfde spoed als een eigen zaak, met de gevraagde vormen tenzij strijdig met de grondbeginselen van ons recht. -/
@[artikel "5.4.5" 1, artikel "5.4.5" 2, artikel "5.4.5" 3, artikel "5.4.5" 4, artikel "5.4.5" 6, artikel "5.4.5" 7]
def art5_4_5_vormVolgen (strijdMetGrondbeginselen : Bool) : Bool := !strijdMetGrondbeginselen

/-- Art. 5.4.6: opschorten bij een lopend Nederlands onderzoek of gebruik in een andere procedure; daarna alsnog uitvoeren. -/
@[artikel "5.4.6" 1, artikel "5.4.6" 2, artikel "5.4.6" 3]
def art5_4_6_opschorten (belangLopendOnderzoek inAnderProcesGebruikt : Bool) : Bool := belangLopendOnderzoek || inAnderProcesGebruikt

/-- De bevelen die altijd worden uitgevoerd (art. 5.4.7 lid 3). -/
@[artikel "5.4.7" 3]
inductive AltijdUitvoeren where
  /-- a -/ | bestaandBewijs
  /-- b -/ | politiegegevens
  /-- c -/ | horen
  /-- d -/ | identificatieAansluiting
  /-- e: geen dwangmiddel en geen genoemde bijzondere bevoegdheid. -/ | lichteBevoegdheid
  deriving DecidableEq, Repr

/-- Wat de officier met de gevraagde bevoegdheid doet (art. 5.4.7). -/
@[artikel "5.4.7" 1, artikel "5.4.7" 2, artikel "5.4.7" 4, artikel "5.4.7" 5]
inductive Uitvoeringskeuze where
  | alsGevraagd
  /-- Na bericht aan de andere staat, die kan intrekken of aanvullen (lid 5). -/
  | andereBevoegdheid
  | nietMogelijk
  deriving DecidableEq, Repr

/-- Art. 5.4.7 lid 1–5: zoals gevraagd als dat hier zou mogen (zonder toets aan evenredigheid), anders een andere bevoegdheid met hetzelfde resultaat;
een lichter middel mag altijd. -/
@[artikel "5.4.7" 1, artikel "5.4.7" 2, artikel "5.4.7" 3, artikel "5.4.7" 4, artikel "5.4.7" 5]
def art5_4_7_keuze (altijd : Option AltijdUitvoeren) (hierToegestaan alternatief lichterGekozen : Bool) : Uitvoeringskeuze :=
  if altijd.isSome then .alsGevraagd
  else if lichterGekozen then .andereBevoegdheid
  else if hierToegestaan then .alsGevraagd
  else if alternatief then .andereBevoegdheid else .nietMogelijk

/-- Art. 5.4.8: zo nodig voert de rechter-commissaris uit, op vordering van de officier. -/
@[artikel "5.4.8" 1, artikel "5.4.8" 2]
def art5_4_8_naarRC (nodigOfGewenst : Bool) : Bool := nodigOfGewenst

/-- Art. 5.4.9: wanneer het bewijs naar de andere staat mag. Anders dan bij gewone rechtshulp kan het voorlopig al vóór de uitspraak op het beklag. -/
@[artikel "5.4.9" 1, artikel "5.4.9" 2, artikel "5.4.9" 3, artikel "5.4.9" 4]
def art5_4_9_overdragen (beklagLooptNog spoedGemotiveerd onomkeerbareSchade : Bool) : Bool :=
  !beklagLooptNog || (spoedGemotiveerd && !onomkeerbareSchade)

/-- Art. 5.4.10 lid 1–3 en 5: klagen binnen veertien dagen; de rechter onderzoekt de gronden van het bevel zelf niet. De behandeling is openbaar: lid 3
noemt sinds 1 juli 2025 ook art. 552a lid 7. -/
@[artikel "5.4.10" 1, artikel "5.4.10" 2, artikel "5.4.10" 3, artikel "5.4.10" 5]
def art5_4_10_klaagschriftTot (kennisgeving : Dag) : Dag := uitersteDag kennisgeving 14

/-- Art. 5.4.10 lid 4: de rechtbank dertig dagen, de Hoge Raad negentig dagen na de schriftuur. -/
@[artikel "5.4.10" 4]
def art5_4_10_beslistermijn (hogeRaad : Bool) : Nat := if hogeRaad then 90 else 30

/-- Art. 5.4.11 en 5.4.12: buitenlandse ambtenaren gelden voor misdrijven als Nederlandse; de staat vergoedt schade; over uitzonderlijk hoge kosten wordt
overlegd, en de andere staat trekt in of betaalt. -/
@[artikel "5.4.11" 1, artikel "5.4.11" 2, artikel "5.4.11" 3, artikel "5.4.12" 1, artikel "5.4.12" 2]
def art5_4_12_kostenVoorAnder (kosten gewoon : Nat) (gehandhaafd : Bool) : Nat := if gehandhaafd then kosten - gewoon else 0

/-! ## Bijzondere bevelen (art. 5.4.13–5.4.20) -/

/-- Art. 5.4.13: videoverhoor door de rechter-commissaris; het kan worden geweigerd als de verdachte niet toestemt of bij strijd met de grondbeginselen. De
gehoorde heeft de rechten van beide landen. -/
@[artikel "5.4.13" 1, artikel "5.4.13" 2, artikel "5.4.13" 3, artikel "5.4.13" 4, artikel "5.4.13" 5, artikel "5.4.13" 6]
def art5_4_13_magWeigeren (wie : Videogehoorde) (stemtToe strijdMetGrondbeginselen : Bool) : Bool :=
  (wie == .verdachte && !stemtToe) || strijdMetGrondbeginselen

/-- De tijdelijke overbrenging van een gedetineerde (art. 5.4.14, 5.4.15, 5.4.26 en 5.4.27). -/
@[artikel "5.4.14" 1, artikel "5.4.14" 2]
structure Overbrenging where
  stemtToe : Bool
  verlengtVrijheidsbeneming : Bool
  deriving DecidableEq, Repr

/-- Art. 5.4.14 lid 2 en 3: kan de officier een buitenlands bevel weigeren? Bij twijfel over leeftijd of gesteldheid krijgt de vertegenwoordiger het
woord. -/
@[artikel "5.4.14" 1, artikel "5.4.14" 2, artikel "5.4.14" 3]
def Overbrenging.magWeigeren (o : Overbrenging) : Bool := !o.stemtToe || o.verlengtVrijheidsbeneming

/-- Art. 5.4.27 lid 1–4: mag Nederland zelf zo'n bevel uitvaardigen? -/
@[artikel "5.4.27" 1, artikel "5.4.27" 2, artikel "5.4.27" 3, artikel "5.4.27" 4]
def Overbrenging.magUitvaardigen (o : Overbrenging) : Bool := o.stemtToe && !o.verlengtVrijheidsbeneming

/-- **Wat Nederland zelf nooit mag vragen, mag het voor een ander land wel uitvoeren**: iemand zonder toestemming overbrengen. Uitvaardigen is dan
verboden, uitvoeren *kan* de officier weigeren. -/
theorem art5_4_27_strenger (o : Overbrenging) : o.magUitvaardigen = !o.magWeigeren := by
  obtain ⟨a, b⟩ := o; cases a <;> cases b <;> rfl

/-- Een land bij een onderzoeksbevel. -/
inductive Bevelstaat where
  | uitvaardigend
  | uitvoerend
  deriving DecidableEq, Repr

/-- De hechtenis "op het grondgebied van de uitvaardigende staat" telt af (art. 5.4.14 lid 5–7 en 5.4.27 lid 5–7, met dezelfde woorden). -/
@[artikel "5.4.14" 4, artikel "5.4.14" 5, artikel "5.4.14" 6, artikel "5.4.14" 7, artikel "5.4.27" 5, artikel "5.4.27" 6, artikel "5.4.27" 7]
def art5_4_14_teltAf (hechtenisIn : Bevelstaat) : Bool := hechtenisIn == .uitvaardigend

/-- **Art. 5.4.27 lid 5 en 6 noemen het verkeerde land.** Vaardigt Nederland het bevel uit, dan zit de betrokkene in de *uitvoerende* staat vast; naar de
letter telt die tijd niet af. De leden zijn overgenomen uit art. 5.4.14, waar Nederland juist de uitvoerende staat is. Bedoeld is de tijd in het andere
land. -/
theorem art5_4_27_verkeerdLand : art5_4_14_teltAf .uitvoerend = false := by decide

/-- Art. 5.4.15 en 5.4.26: wie hierheen komt, zit hier in verzekering, tot de grond in het andere land vervalt; de kosten draagt wie het bevel gaf. -/
@[artikel "5.4.15" 1, artikel "5.4.15" 2, artikel "5.4.15" 3, artikel "5.4.15" 4, artikel "5.4.15" 7, artikel "5.4.26" 1, artikel "5.4.26" 2,
  artikel "5.4.26" 3, artikel "5.4.26" 4, artikel "5.4.26" 5, artikel "5.4.26" 8]
def art5_4_15_inVerzekering (grondInAndereStaatBestaat : Bool) : Bool := grondInAndereStaatBestaat

/-- De artikelen die bij die verzekering van overeenkomstige toepassing zijn. -/
@[artikel "5.4.15" 3, artikel "5.4.26" 4]
def art5_4_15_artikelen (nederlandVaardigtUit : Bool) : List String :=
  if nederlandVaardigtUit then ["54", "56"] else ["57", "58", "59", "59a", "59b", "59c"]

/-- **Voor dezelfde verzekering gelden twee verschillende stellen regels.** Bij een buitenlands bevel gelden de regels over inverzekeringstelling met
toetsing door de rechter-commissaris (art. 57–59c); bij een Nederlands bevel verwijst art. 5.4.26 lid 4 naar aanhouding en onderzoek aan het lichaam (art. 54
en 56 lid 1), dus niet naar de toets van art. 59a. -/
theorem art5_4_26_andereArtikelen : "59a" ∈ art5_4_15_artikelen false ∧ "59a" ∉ art5_4_15_artikelen true := by decide

/-- Art. 5.4.15 lid 5 en 6 en 5.4.26 lid 6 en 7: vrijgeleide voor eerdere feiten, tot vijftien opeenvolgende dagen nadat zijn aanwezigheid niet meer nodig
was en hij kon vertrekken, of bij terugkeer. -/
@[artikel "5.4.15" 5, artikel "5.4.15" 6, artikel "5.4.26" 6, artikel "5.4.26" 7]
def art5_4_15_vrijgeleide (dagenKunnenVertrekken : Nat) (nogHierOfTeruggekeerd : Bool) : Bool :=
  decide (dagenKunnenVertrekken < 15) || !nogHierOfTeruggekeerd

/-- Art. 5.4.16: vervoer over Nederlands grondgebied met toestemming van de officier. -/
@[artikel "5.4.16"]
def art5_4_16_doorvoer (toestemmingOfficier : Bool) : Bool := toestemmingOfficier

/-- Art. 5.4.17 en 5.4.19: een tap, toekomstige gegevens, gecontroleerde aflevering of infiltratie kan worden geweigerd als het hier niet zou mogen; bij
infiltratie ook als er geen overeenstemming is. -/
@[artikel "5.4.17" 1, artikel "5.4.17" 2, artikel "5.4.17" 3, artikel "5.4.19" 1, artikel "5.4.19" 2, artikel "5.4.19" 3]
def art5_4_19_magWeigeren (hierToegestaan infiltratie overeenstemming : Bool) : Bool := !hierToegestaan || (infiltratie && !overeenstemming)

/-- Art. 5.4.18 lid 1–3 en 5: een kennisgeving van een tap: de rechter-commissaris beslist binnen 48 uur, de officier antwoordt binnen 96 uur. In minuten na
de ontvangst door de officier; `rcOntvangt` is de ontvangst door de rechter-commissaris. -/
@[artikel "5.4.18" 1, artikel "5.4.18" 2, artikel "5.4.18" 3, artikel "5.4.18" 5]
def art5_4_18_opTijd (rcOntvangt rcBeslist antwoord : Nat) : Bool := decide (rcBeslist ≤ rcOntvangt + uur 48) && decide (antwoord ≤ uur 96)

/-- Gaat het stuk binnen 48 uur naar de rechter-commissaris, dan valt zijn beslissing altijd binnen de antwoordtermijn. -/
theorem art5_4_18_past (r b : Nat) (h1 : r ≤ uur 48) (h2 : b ≤ r + uur 48) : b ≤ uur 96 := by
  simp only [uur] at *; omega

/-- De voorwaarden bij de instemming (art. 5.4.18 lid 4): alleen art. 218 is genoemd. -/
@[artikel "5.4.18" 4]
def art5_4_18_voorwaarden : Tapvoorwaarden := ⟨true, false, true⟩

/-- **Journalisten zijn bij het onderzoeksbevel vergeten.** Bij gewone rechtshulp moeten gesprekken met geheimhouders én met journalisten (art. 218a)
worden vernietigd; bij een Europese kennisgeving noemt de wet alleen art. 218. -/
theorem art5_4_18_journalist : art5_4_18_voorwaarden.journalistenBeschermd = false ∧ art5_1_13_voorwaarden.journalistenBeschermd = true := by decide

/-- Art. 5.4.20: over het veiligstellen van bewijs wordt binnen vierentwintig uur beslist; de duur kan met voorwaarden worden beperkt. -/
@[artikel "5.4.20" 1, artikel "5.4.20" 2]
def art5_4_20_beslistermijn : Nat := uur 24

/-! ## Uitvaardigen door Nederland (art. 5.4.21–5.4.31) -/

/-- Art. 5.4.21: een Nederlands bevel: door officier, rechter-commissaris of gerecht, noodzakelijk en evenredig, en hier ook toegestaan. -/
@[artikel "5.4.21" 1, artikel "5.4.21" 2]
def art5_4_21_uitvaardigen (wie : Rechtshulpautoriteit) (noodzakelijkEvenredig hierToegestaan : Bool) : Bool :=
  (wie == .officier || wie == .rechterCommissaris || wie == .feitenrechter) && noodzakelijkEvenredig && hierToegestaan

/-- **Evenredigheid toetst alleen het land dat het bevel geeft.** Nederland toetst haar bij zijn eigen bevel, niet bij een buitenlands bevel (art. 5.4.7
lid 1); daar kan het alleen overleggen (art. 5.4.3 lid 5). -/
theorem art5_4_21_evenredigheid (w : Rechtshulpautoriteit) : art5_4_21_uitvaardigen w false true = false := by cases w <;> rfl

/-- Art. 5.4.22 en 5.4.23: formulier, inhoud als bij art. 5.4.3, reden bij ingrijpende bevoegdheden, vertaald, en rechtstreeks toegezonden. -/
@[artikel "5.4.22" 1, artikel "5.4.22" 2, artikel "5.4.22" 3, artikel "5.4.22" 4, artikel "5.4.22" 5, artikel "5.4.22" 6, artikel "5.4.23" 1,
  artikel "5.4.23" 2]
def art5_4_22_inOrde (i : OnderzoeksbevelInhoud) (redenVereist redenGegeven vertaald : Bool) : Bool :=
  i.vatbaar true && (!redenVereist || redenGegeven) && vertaald

/-- Art. 5.4.24 en 5.4.25: bij bevriezing van bewijs staat vermeld waar het blijft en tot wanneer; voor een videoverhoor gelden de regels over het verhoor
door de rechter-commissaris of het gerecht. -/
@[artikel "5.4.24" 1, artikel "5.4.24" 2, artikel "5.4.25" 1, artikel "5.4.25" 2, artikel "5.4.25" 3, artikel "5.4.25" 4]
def art5_4_24_volledig (blijftInAndereStaat : Bool) (datum : Option Dag) : Bool := !blijftInAndereStaat || datum.isSome

/-- Art. 5.4.28 en 5.4.29: een tap in het buitenland; is geen hulp nodig, dan volstaat een kennisgeving: vooraf als bekend is dat hij daar is, anders zodra
dat blijkt. -/
@[artikel "5.4.28" 1, artikel "5.4.28" 2, artikel "5.4.28" 3, artikel "5.4.28" 4, artikel "5.4.29" 1, artikel "5.4.29" 2]
def art5_4_29_vooraf (hulpNodig bekendDatHijDaarIs : Bool) : Bool := hulpNodig || bekendDatHijDaarIs

/-- Art. 5.4.30 en 5.4.31: nadere regels bij algemene maatregel van bestuur en ministeriële regeling. -/
@[artikel "5.4.30", artikel "5.4.31"]
def art5_4_30_nadereRegelsVerplicht : Bool := false

end Wetgeving.WetboekVanStrafvordering
