import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Communicatie
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H05.Kennisneming

/-!
# Wiv 2017: toegang tot plaatsen en verslag aan de betrokkene (art. 58, 59 en 165)

Bron: zie `H01/Begrippen.lean`. Hoe dit past in de Algemene wet op het binnentreden en art. 12 van de Grondwet staat in
`Samenhang/Grondwet.lean`.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-- Art. 58 lid 1: waarvoor de diensten toegang hebben tot elke plaats. -/
@[artikel "58" 1]
inductive Toegangsdoel where
  | observatiemiddel            -- a
  | volgmiddel                  -- b
  | doorzoeken                  -- c
  | binnendringen               -- d
  | tap                         -- e
  /-- f: gegevens over telecommunicatie-apparatuur, om een tap mogelijk te maken. -/
  | apparatuurgegevens (t : Tapdoelwit)
  /-- Lid 4: een hulpmiddel weghalen nadat de toestemming is geëindigd. -/
  | hulpmiddelVerwijderen
  | ander
  deriving DecidableEq, Repr

/-- Art. 58 lid 1 onder f volgens de letter: de toestemming is verleend "overeenkomstig artikel 47, zesde lid", dus bij een
onbekende identiteit. -/
@[artikel "58" 1]
def art58_f_letterlijk (t : Tapdoelwit) : Bool := t.voorwaarden.contains .identiteitAanvullen

/-- Dezelfde bepaling met een verwijzing naar art. 47 lid 4: bij een onbekend nummer of technisch kenmerk. -/
@[artikel "58" 1]
def art58_f_bedoeld (t : Tapdoelwit) : Bool := t.voorwaarden.contains .eerstKenmerk

/-- **De verwijzing in art. 58 lid 1 onder f lijkt fout.** Gegevens van apparatuur zijn nodig om een nummer te vinden. Is
alleen het nummer onbekend, dan geeft de letter geen toegang, terwijl de tap daarop wacht. Is alleen de identiteit onbekend,
dan geeft de letter wel toegang, terwijl er al mag worden getapt. -/
@[verkeerdeVerwijzing in "58" lid 1 onder "f", staat "47" lid 6, bedoeld "47" lid 4]
theorem art58_f_verwijzing :
    let nummerOnbekend : Tapdoelwit := ⟨none, true⟩
    let identiteitOnbekend : Tapdoelwit := ⟨some .nummer, false⟩
    (art58_f_letterlijk nummerOnbekend = false ∧ nummerOnbekend.tappenMag = false ∧ art58_f_bedoeld nummerOnbekend = true) ∧
      (art58_f_letterlijk identiteitOnbekend = true ∧ identiteitOnbekend.tappenMag = true ∧
        art58_f_bedoeld identiteitOnbekend = false) := by
  decide

/-- Art. 58 lid 1 en 4: geeft het doel toegang? Bij onderdeel f geldt hier de letter. -/
@[artikel "58" 1, artikel "58" 4]
def Toegangsdoel.geeftToegang : Toegangsdoel → Bool
  | .apparatuurgegevens t => art58_f_letterlijk t
  | .ander => false
  | _ => true

/-- Een plaats betreden zonder toestemming van de rechthebbende. -/
@[artikel "58"]
structure Betreding where
  doel : Toegangsdoel
  redelijkerwijsNodig : Bool
  /-- Lid 2: aangewezen door het hoofd van de dienst. -/
  aangewezen : Bool
  woning : Bool
  /-- Lid 3: wie de machtiging gaf. -/
  machtiging : Option Verlener := none
  deriving DecidableEq, Repr

/-- Art. 58 lid 3: de minister, of namens hem het hoofd van de dienst, geeft de machtiging. -/
@[artikel "58" 3]
def art58_lid3_gevers : List Verlener := [.minister, .hoofd]

/-- Art. 58 lid 1–3: mag de plaats worden betreden? Voor een woning is een machtiging nodig (art. 2 Algemene wet op het
binnentreden). Volgens art. 141 geldt dat ook op Bonaire, Sint Eustatius en Saba. -/
@[artikel "58" 1, artikel "58" 2, artikel "58" 3, artikel "58" 4, artikel "141"]
def Betreding.toegestaan (b : Betreding) : Bool :=
  b.doel.geeftToegang && b.redelijkerwijsNodig && b.aangewezen && (!b.woning || b.machtiging.any (art58_lid3_gevers.contains ·))

/-- Een woning in zonder machtiging mag niet. Ook niet met de machtiging van een ambtenaar aan wie het hoofd andere
toestemmingen overlaat. -/
theorem art58_woningMachtiging (b : Betreding) (hw : b.woning = true) (h
    : b.machtiging = none ∨ b.machtiging = some .aangewezenAmbtenaar) :
    b.toegestaan = false := by
  rcases h with h | h <;> simp [Betreding.toegestaan, hw, h, art58_lid3_gevers]

/-! ## Art. 59: verslag achteraf -/

/-- Een beëindigde inzet, voor de vraag of de betrokkene verslag krijgt. -/
@[artikel "59"]
structure BeeindigdeInzet where
  bevoegdheid : Bevoegdheid
  /-- Er is een woning betreden zonder toestemming van de bewoner. -/
  woningBetreden : Bool := false
  begonnen : Dag
  beeindigd : Dag
  /-- Lid 5: vastgesteld dat verslag redelijkerwijs niet mogelijk is. -/
  redelijkerwijsOnmogelijk : Bool := false
  /-- Lid 7: verslag onthult bronnen, een toepassing van een methode of een helper, of schaadt ernstig betrekkingen met
  andere landen. -/
  onthultOfSchaadt : Bool := false
  /-- Wat er over de persoon in onderzoek is vastgelegd; lid 6 past daarop art. 82 toe. -/
  gegevens : List Onderzoeksgegeven := []
  deriving DecidableEq, Repr

/-- Art. 165: art. 59 geldt niet voor wat vóór 29 mei 2002 plaatsvond. -/
@[artikel "165"]
def art165_grens : Datum := ⟨2002, 5, 29⟩

/-- Art. 59 lid 1 en 165: bij welke bevoegdheden moet de minister nagaan of verslag kan worden gedaan? Alleen art. 44 lid 1,
47 lid 1 en het betreden van een woning. Art. 47 lid 8 gaat over de bevoegdheid van lid 1 en telt dus mee. -/
@[artikel "59" 1, artikel "165"]
def BeeindigdeInzet.verslagplichtig (z : BeeindigdeInzet) : Bool :=
  ([Bevoegdheid.brievenOpenen, .tap, .tapMilitairVerkeer].contains z.bevoegdheid || z.woningBetreden) &&
    decide (art165_grens.nr ≤ z.begonnen)

/-- De uitkomst van het onderzoek van art. 59 op een dag. -/
@[artikel "59" 1, artikel "59" 2, artikel "59" 5, artikel "59" 6, artikel "59" 7]
inductive Verslagstand where
  /-- Er is geen plicht (meer). -/
  | geenPlicht
  /-- De vijf jaar zijn nog niet om. -/
  | wachten
  /-- Uitgesteld; volgend jaar opnieuw kijken. De commissie van toezicht hoort waarom (lid 2). -/
  | uitstel
  /-- Zo spoedig mogelijk uitbrengen. -/
  | uitbrengen
  deriving DecidableEq, Repr

/-- Art. 59 lid 1 en 5–7. -/
@[artikel "59" 1, artikel "59" 5, artikel "59" 6, artikel "59" 7]
def BeeindigdeInzet.stand (z : BeeindigdeInzet) (dag : Dag) : Verslagstand :=
  if !z.verslagplichtig || z.redelijkerwijsOnmogelijk || z.onthultOfSchaadt then .geenPlicht
  else if dag < (Termijn.jaren 5).eind z.beeindigd then .wachten
  else if art82_afwijzen z.gegevens dag then .uitstel
  else .uitbrengen

/-- **Wie is gehackt, met bulk is onderschept of door een agent is benaderd, hoort dat nooit van de minister**, tenzij
daarvoor zijn woning is betreden. -/
theorem art59_nooitVerslag (z : BeeindigdeInzet) (dag : Dag) (hw : z.woningBetreden = false)
    (h : z.bevoegdheid ∈ [Bevoegdheid.binnendringen, .bulkinterceptie, .bulkSelecteren, .agent, .observerenInWoning,
      .verkeersgegevens]) :
    z.stand dag = .geenPlicht := by
  have : ([Bevoegdheid.brievenOpenen, .tap, .tapMilitairVerkeer].contains z.bevoegdheid) = false := by
    generalize z.bevoegdheid = b at h
    revert h; cases b <;> decide
  simp only [BeeindigdeInzet.stand, BeeindigdeInzet.verslagplichtig, this, hw]
  rfl

/-- **Zolang inzage zou worden geweigerd, komt er geen verslag** (lid 6). De twee wegen naar openheid gaan samen open en dicht. -/
theorem art59_lid6_volgtArt82 (z : BeeindigdeInzet) (dag : Dag) (h : art82_antwoord z.gegevens dag ≠ none)
    : z.stand dag ≠ .uitbrengen := by
  have : art82_afwijzen z.gegevens dag = true := by
    cases ha : art82_afwijzen z.gegevens dag with
    | true => rfl
    | false => simp [art82_antwoord, ha] at h
  unfold BeeindigdeInzet.stand
  rw [this]
  repeat' split
  all_goals first | (simp; done) | contradiction

/-- **De letter van lid 6 geeft een vreemd gevolg.** Zijn alle gegevens van een tap inmiddels vernietigd, dan zou inzage
worden geweigerd omdat er "geen gegevens zijn verwerkt". Leest men dat als "zijn er geen gegevens meer", dan wordt het
verslag elk jaar opnieuw uitgesteld. -/
theorem art59_lid6_leegDossier (dag : Dag) (z : BeeindigdeInzet) (h : z.gegevens = []) : z.stand dag ≠ .uitbrengen :=
  art59_lid6_volgtArt82 z dag (by simp [h, art82_antwoord, art82_afwijzen])

/-- Een tap die op 1 februari 2019 stopte: vanaf 1 februari 2024 onderzoekt de minister of verslag kan. Met oude, afgesloten
gegevens kan dat pas als ook de termijn van art. 82 om is. -/
theorem art59_tijdlijn :
    let z : BeeindigdeInzet := { bevoegdheid := .tap, begonnen := Datum.nr ⟨2018, 11, 1⟩, beeindigd := Datum.nr ⟨2019, 2, 1⟩
                                 gegevens := [⟨Datum.nr ⟨2019, 2, 1⟩, false, false⟩] }
    z.stand (Datum.nr ⟨2024, 1, 31⟩) = .wachten ∧ z.stand (Datum.nr ⟨2024, 2, 1⟩) = .uitstel ∧
      z.stand (Datum.nr ⟨2024, 2, 2⟩) = .uitbrengen := by
  decide +kernel

/-- Art. 59 lid 3: een verslag bevat uitsluitend deze gegevens. -/
@[artikel "59" 3]
inductive Verslagonderdeel where
  | identiteit | soortBevoegdheid | verlener | datumToestemming | periodeEnWoning
  | reden | opbrengst
  deriving DecidableEq, Repr

@[artikel "59" 3]
def Verslagonderdeel.toegestaan : Verslagonderdeel → Bool
  | .reden | .opbrengst => false
  | _ => true

/-- De betrokkene hoort dat en wanneer hij is getapt, maar niet waarom of met welk resultaat. -/
theorem art59_lid3_nietWaarom : Verslagonderdeel.periodeEnWoning.toegestaan = true ∧ Verslagonderdeel.reden.toegestaan = false ∧
    Verslagonderdeel.opbrengst.toegestaan = false := by decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
