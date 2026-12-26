import Basis.Tijd
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Aanvraag
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Termijnen

/-!
# Awb, afdeling 2.3 (art. 2:7–2:27): verkeer langs elektronische weg

Bron: BWBR0005537, toestand 2026-12-17. <https://wetten.overheid.nl/BWBR0005537/2026-12-17>

De afdeling is per 1 januari 2026 vervangen. Een burger mag berichten in een procedure nu altijd elektronisch sturen, ook
als het bestuursorgaan die weg niet heeft geopend. Art. 2:10 lid 2 is nog niet in werking en staat hier niet.
-/

namespace Wetgeving.Awb

/-! ## Algemeen (art. 2:7) -/

/-- Art. 2:7 lid 1: een bericht kan elektronisch, tenzij een vormvoorschrift zich daartegen verzet. -/
@[artikel "2:7" 1]
def art2_7_mogelijk (vormvoorschriftVerzetZich : Bool) : Bool := !vormvoorschriftVerzetZich

/-- Aan wie een bericht is gericht (art. 2:7 lid 2). -/
@[artikel "2:7" 2]
inductive Berichtrichting where
  /-- Tot een of meer geadresseerden, zoals een beschikking of een aanvraag. -/
  | geadresseerden
  /-- Niet tot geadresseerden, zoals een kennisgeving aan iedereen. -/
  | algemeen
  deriving DecidableEq, Repr

/-- Art. 2:7 lid 2: de elektronische weg wordt niet voorgeschreven voor een bericht aan een geadresseerde. Dat geldt in
beide richtingen: ook een bestuursorgaan is geadresseerde. Een bijzondere wet kan hiervan afwijken. -/
@[artikel "2:7" 2]
def art2_7_lid2_magVoorschrijven : Berichtrichting → Bool
  | .geadresseerden => false
  | .algemeen => true

/-! ## Van bestuursorgaan naar burger (art. 2:8–2:12) -/

/-- Een elektronisch bericht van een bestuursorgaan aan een geadresseerde. -/
@[artikel "2:8", artikel "2:9"]
structure UitgaandBericht where
  vormvoorschriftVerzetZich : Bool := false
  /-- Art. 2:8: de geadresseerde heeft uitdrukkelijk kenbaar gemaakt langs deze weg voldoende bereikbaar te zijn. -/
  uitdrukkelijkBereikbaar : Bool
  /-- Art. 2:9: voldoende betrouwbaar, gelet op aard, inhoud en doel (open norm). -/
  betrouwbaar : Bool
  /-- Art. 2:9: voldoende vertrouwelijk, gelet op aard, inhoud en doel (open norm). -/
  vertrouwelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 2:7 lid 1, 2:8 en 2:9: het bestuursorgaan mag het bericht zo verzenden. -/
@[artikel "2:7" 1, artikel "2:8", artikel "2:9"]
def UitgaandBericht.voldoet (b : UitgaandBericht) : Bool :=
  art2_7_mogelijk b.vormvoorschriftVerzetZich && b.uitdrukkelijkBereikbaar && b.betrouwbaar && b.vertrouwelijk

/-- **De papieren weg blijft open.** Het bestuursorgaan kan iemand niet verplichten tot elektronisch verkeer, en zonder
diens uitdrukkelijke instemming voldoet een elektronisch bericht nooit, hoe veilig ook. -/
theorem art2_8_nietZonderInstemming (b : UitgaandBericht) (h : b.uitdrukkelijkBereikbaar = false) :
    b.voldoet = false ∧ art2_7_lid2_magVoorschrijven .geadresseerden = false := by
  simp [UitgaandBericht.voldoet, art2_7_lid2_magVoorschrijven, h]

/-- De kennisgeving dat er een bericht klaarstaat (art. 2:10). -/
@[artikel "2:10"]
structure Berichtkennisgeving where
  /-- Lid 1: het bericht is geplaatst in een systeem waarin de geadresseerde er toegang toe heeft. -/
  inSysteemGeplaatst : Bool
  /-- Lid 1, slot: de geadresseerde wil geen kennisgevingen ontvangen. -/
  afgemeld : Bool := false
  /-- Het aantal uren tussen plaatsing en kennisgeving; `none` als er geen kennisgeving is verzonden. -/
  urenNaPlaatsing : Option Nat
  /-- Art. 2:22 lid 2: de geadresseerde heeft de kennisgeving ontvangen. -/
  ontvangen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:10 lid 1: de kennisgeving volgt elektronisch binnen 48 uur. -/
@[artikel "2:10" 1]
def art2_10_lid1_nageleefd (k : Berichtkennisgeving) : Bool :=
  !k.inSysteemGeplaatst || k.afgemeld || k.urenNaPlaatsing.any (· ≤ 48)

/-- Een systeem waarin een bestuursorgaan berichten klaarzet (art. 2:10 lid 3 en 2:19 onder c). -/
@[artikel "2:10" 3, artikel "2:19"]
inductive Berichtvoorziening where
  /-- De voorziening van art. 5 lid 1 onder f van de Wet digitale overheid. -/
  | wetDigitaleOverheid
  | andere
  deriving DecidableEq, Repr

vereist WetDigitaleOverheid art "5" lid 1 voor Berichtvoorziening omdat "art. 2:10 lid 3, 2:19 en 2:27: onder f"

/-- Art. 2:10 lid 3: over welke plaatsingen een kennisgeving moet worden gestuurd. Staat het bericht in beide soorten
voorzieningen, dan is die over de eerste genoeg. -/
@[artikel "2:10" 3]
def art2_10_lid3_kennisgevingOver (plaatsingen : List Berichtvoorziening) : List Berichtvoorziening :=
  if plaatsingen.contains .wetDigitaleOverheid then [.wetDigitaleOverheid] else plaatsingen

/-- Wat er gebeurt als een bericht of kennisgeving niet kan worden bezorgd (art. 2:11 lid 1 en 2). -/
@[artikel "2:11" 1, artikel "2:11" 2]
inductive Onbezorgbaar where
  /-- Lid 1: het bericht zelf. -/
  | bericht
  /-- Lid 2: de kennisgeving van art. 2:10. -/
  | kennisgeving
  deriving DecidableEq, Repr

/-- Wat het bestuursorgaan daarna doet (art. 2:11 lid 1 en 2). -/
@[artikel "2:11" 1, artikel "2:11" 2]
inductive Vervolgstap where
  | nogmaals
  /-- Lid 1: verzending op een andere wijze, bijvoorbeeld per post. -/
  | andereWijze
  /-- Lid 2: een inspanning om de geadresseerde anders te informeren over het probleem en wat hij eraan kan doen. -/
  | inspanningInformeren
  deriving DecidableEq, Repr

/-- Art. 2:11 lid 1 en 2: deze stap is genoeg. Bij het bericht zelf telt alleen een nieuwe verzending; een inspanning om
de geadresseerde in te lichten volstaat daar niet. -/
@[artikel "2:11" 1, artikel "2:11" 2]
def Vervolgstap.voldoet : Onbezorgbaar → Vervolgstap → Bool
  | _, .nogmaals => true
  | .bericht, .andereWijze => true
  | .bericht, .inspanningInformeren => false
  | .kennisgeving, .inspanningInformeren => true
  | .kennisgeving, .andereWijze => false

/-- Bij een onbezorgbaar bericht kan het bestuursorgaan niet volstaan met een poging tot informeren; bij een
onbezorgbare kennisgeving wel. -/
theorem art2_11_inspanning (o : Onbezorgbaar) :
    Vervolgstap.inspanningInformeren.voldoet o = true ↔ o = .kennisgeving := by cases o <;> decide

/-- Art. 2:12: een verzonden bericht wordt gewijzigd of ingetrokken door een nieuw bericht dat dat vermeldt. -/
@[artikel "2:12"]
def art2_12_gewijzigdOfIngetrokken (nieuwBerichtVerzonden vermeldtWijzigingOfIntrekking : Bool) : Bool :=
  nieuwBerichtVerzonden && vermeldtWijzigingOfIntrekking

/-- Een bericht stilzwijgend uit het systeem halen wijzigt niets. -/
theorem art2_12_nietStilzwijgend (v : Bool) : art2_12_gewijzigdOfIngetrokken false v = false := rfl

/-! ## Van burger naar bestuursorgaan (art. 2:13–2:17) -/

/-- Welk soort bericht iemand aan een bestuursorgaan stuurt (art. 2:13 lid 1 en 2:14). -/
@[artikel "2:13" 1, artikel "2:14"]
inductive Berichtsoort where
  /-- Deel van een procedure over een besluit, zoals een aanvraag, bezwaarschrift of ingebrekestelling. -/
  | besluitprocedure
  | klachtprocedure
  /-- Krachtens een ander wettelijk voorschrift voorgeschreven, zoals een melding. -/
  | voorgeschreven
  /-- Art. 2:14: ieder ander bericht. -/
  | ander
  deriving DecidableEq, Repr

/-- Een elektronisch bericht aan een bestuursorgaan (art. 2:13–2:15). -/
@[artikel "2:13", artikel "2:14", artikel "2:15"]
structure InkomendBericht where
  soort : Berichtsoort
  /-- Art. 2:13 lid 4: een tijdelijke regeling zondert dit bericht aan dit bestuursorgaan in deze periode uit. -/
  tijdelijkUitgezonderd : Bool := false
  vormvoorschriftVerzetZich : Bool := false
  /-- Art. 2:13 lid 2: verzonden op de wijze die voor dit type bericht is aangewezen. -/
  opAangewezenWijze : Bool := true
  /-- Art. 2:14: het bestuursorgaan heeft kenbaar gemaakt dat deze weg is geopend. -/
  wegGeopend : Bool := false
  /-- Art. 2:13 lid 3 en 2:14: het bericht voldoet aan de nadere eisen, als die zijn gesteld. -/
  voldoetAanNadereEisen : Bool := true
  /-- Art. 2:15 lid 1: de gegevens en bescheiden aanvaarden zou onevenredig belasten. -/
  onevenredigeBelasting : Bool := false
  /-- Art. 2:15 lid 2: de betrouwbaarheid of vertrouwelijkheid is onvoldoende gewaarborgd. -/
  onvoldoendeGewaarborgd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:13 lid 1 en 4: een ieder heeft het recht dit bericht elektronisch te zenden. -/
@[artikel "2:13" 1, artikel "2:13" 4]
def InkomendBericht.rechtOpElektronisch (i : InkomendBericht) : Bool :=
  i.soort != .ander && !i.tijdelijkUitgezonderd

/-- Art. 2:7 lid 1, 2:13 en 2:14: het bericht is langs een juiste elektronische weg verzonden. Zonder het recht van
art. 2:13 lid 1 hangt het ervan af of het bestuursorgaan de weg heeft geopend. Dat is hier ook aangenomen voor een
bericht dat tijdelijk is uitgezonderd. -/
@[artikel "2:7" 1, artikel "2:13" 1, artikel "2:13" 2, artikel "2:13" 3, artikel "2:14"]
def InkomendBericht.kanVerzenden (i : InkomendBericht) : Bool :=
  art2_7_mogelijk i.vormvoorschriftVerzetZich && i.voldoetAanNadereEisen &&
    (if i.rechtOpElektronisch then i.opAangewezenWijze else i.wegGeopend)

/-- **Een bestuursorgaan kan de elektronische weg niet meer dichthouden.** Of het de weg heeft geopend, maakt voor een
aanvraag, bezwaarschrift, klacht of voorgeschreven bericht niet uit. -/
theorem art2_13_wegNietNodig (i : InkomendBericht) (h : i.rechtOpElektronisch = true) (b : Bool) :
    { i with wegGeopend := b }.kanVerzenden = i.kanVerzenden := by
  have h' : { i with wegGeopend := b }.rechtOpElektronisch = true := h
  simp [InkomendBericht.kanVerzenden, h, h']

/-- Voor een ander bericht, zoals een losse vraag, is de geopende weg juist beslissend. -/
theorem art2_14_wegNodig (i : InkomendBericht) (h : i.soort = .ander) (hw : i.wegGeopend = false) :
    i.kanVerzenden = false := by
  simp [InkomendBericht.kanVerzenden, InkomendBericht.rechtOpElektronisch, h, hw]

/-- Art. 2:13 lid 2 en 3: de regels die een bestuursorgaan aan het elektronische bericht stelt, zijn toegestaan.
Per type bericht is een voldoende betrouwbare en vertrouwelijke wijze aangewezen, en nadere eisen belemmeren de
elektronische verzending niet onevenredig (open normen). -/
@[artikel "2:13" 2, artikel "2:13" 3]
def art2_13_aanwijzingInOrde (wijzeAangewezen betrouwbaarEnVertrouwelijk : Bool)
    (nadereEisenBelemmerenOnevenredig : Option Bool := none) : Bool :=
  wijzeAangewezen && betrouwbaarEnVertrouwelijk && nadereEisenBelemmerenOnevenredig.all (!·)

/-- Een bestuursorgaan dat niets aanwijst, voldoet niet; ook niet als het verder geen eisen stelt. -/
theorem art2_13_aanwijzenVerplicht (b : Bool) (e : Option Bool) : art2_13_aanwijzingInOrde false b e = false := rfl

/-- Art. 2:15 lid 1 en 2: het bestuursorgaan kan weigeren, voor zover een van deze gronden zich voordoet. -/
@[artikel "2:15" 1, artikel "2:15" 2]
def art2_15_magWeigeren (i : InkomendBericht) : Bool := i.onevenredigeBelasting || i.onvoldoendeGewaarborgd

/-- Art. 2:15 lid 3: elke weigering op grond van dit artikel wordt zo spoedig mogelijk aan de afzender meegedeeld. -/
@[artikel "2:15" 3]
def art2_15_weigeringInOrde (i : InkomendBericht) (zoSpoedigMogelijkMeegedeeld : Bool) : Bool :=
  art2_15_magWeigeren i && zoSpoedigMogelijkMeegedeeld

/-- Een weigering die niet is meegedeeld, is nooit in orde. -/
theorem art2_15_stilzwijgend (i : InkomendBericht) : art2_15_weigeringInOrde i false = false := by
  simp [art2_15_weigeringInOrde]

/-- Een geweigerde aanvraag levert de grond van art. 4:5 lid 1 onder b op, als het orgaan mocht weigeren. -/
@[artikel "2:15"]
def art2_15_grondArt4_5 (i : InkomendBericht) (geweigerd : Bool) : Art4_5_Grond → Prop
  | .geweigerdOpGrondVanArt2_15 => geweigerd = true ∧ art2_15_magWeigeren i = true
  | _ => False

/-- Na een weigering kan de aanvraag dus pas buiten behandeling blijven als de aanvrager haar mocht aanvullen. -/
theorem art2_15_weigeringEistHerstel (i : InkomendBericht) (g : Bool) (herstel : Prop) (e k : Dag)
    (h : art4_5_buitenbehandelingMogelijk (art2_15_grondArt4_5 i g) herstel e k) :
    art2_15_magWeigeren i = true ∧ herstel := by
  obtain ⟨⟨grond, hg⟩, hh, _⟩ := h
  cases grond <;> simp [art2_15_grondArt4_5] at hg
  exact ⟨hg.2, hh⟩

/-- Een bericht als bedoeld in art. 2:13 lid 1 dat niet op de aangewezen wijze is verzonden (art. 2:16). -/
@[artikel "2:16" 1, artikel "2:16" 2]
structure VerkeerdVerzonden where
  /-- Lid 1 onder a: het orgaan kan het zonder nadere bewerking behandelen alsof het juist is ingediend. -/
  behandelbaarZonderBewerking : Bool := false
  /-- Lid 1 onder b. -/
  bezwaarOfAdministratiefBeroep : Bool := false
  /-- Lid 1 onder c: voor dit type bericht is geen wijze aangewezen. -/
  geenWijzeAangewezen : Bool := false
  /-- Lid 2: de gebruikte wijze is voor ten minste één ander type bericht wel aangewezen. -/
  wijzeVoorEnigBericht : Bool
  deriving DecidableEq, Repr

/-- Wat een bestuursorgaan ten minste met zo'n bericht moet doen (art. 2:16). -/
@[artikel "2:16" 1, artikel "2:16" 2]
inductive Art2_16_Reactie where
  /-- Het kan niet volstaan met een verwijzing: het bericht moet in behandeling. -/
  | behandelen
  /-- Lid 1, aanhef: de afzender op de juiste wijze wijzen is genoeg. -/
  | verwijzen
  /-- Lid 2: het hoeft niet te reageren. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 2:16: lid 2 is gelezen zoals het er staat, dus voor elk bericht van lid 1, ook voor een bezwaarschrift. Volgens een
andere lezing gaan de uitzonderingen van lid 1 onder a–c ook voor lid 2 voor. -/
@[artikel "2:16" 1, artikel "2:16" 2]
def art2_16_reactie (v : VerkeerdVerzonden) : Art2_16_Reactie :=
  if !v.wijzeVoorEnigBericht then .geen
  else if v.behandelbaarZonderBewerking || v.bezwaarOfAdministratiefBeroep || v.geenWijzeAangewezen then .behandelen
  else .verwijzen

/-- Een bezwaarschrift dat bij het verkeerde loket binnenkomt, moet in behandeling. Komt het binnen langs een weg die
nergens voor is aangewezen, dan hoeft het bestuursorgaan volgens de letter van lid 2 niet eens te antwoorden. -/
theorem art2_16_bezwaarschrift (a c : Bool) :
    art2_16_reactie ⟨a, true, c, true⟩ = .behandelen ∧ art2_16_reactie ⟨a, true, c, false⟩ = .geen := by
  simp [art2_16_reactie]

/-- Art. 4:5 lid 5: past het bestuursorgaan de aanhef van art. 2:16 lid 1 toe, dan hoeft het geen gelegenheid tot herstel
te geven. Er moet wel een grond zijn om de aanvraag niet te behandelen. -/
@[artikel "4:5" 5]
def art4_5_lid5_zonderHerstel (grondGeldt : Art4_5_Grond → Prop) (v : VerkeerdVerzonden) : Prop :=
  (∃ grond, grondGeldt grond) ∧ art2_16_reactie v = .verwijzen

/-- Kan het bestuursorgaan de aanvraag zonder nadere bewerking behandelen, dan mag het de herstelkans niet overslaan. -/
theorem art4_5_lid5_behandelbaar (g : Art4_5_Grond → Prop) (v : VerkeerdVerzonden)
    (h : v.behandelbaarZonderBewerking = true) : ¬ art4_5_lid5_zonderHerstel g v := by
  rintro ⟨_, hr⟩
  cases hw : v.wijzeVoorEnigBericht <;> simp [art2_16_reactie, h, hw] at hr

/-- Art. 2:17 lid 1: het bestuursorgaan moet de ontvangst bevestigen van een bericht dat juist is verzonden. Dat hoeft niet
als de afzender in hetzelfde systeem ziet dat het er is (a), of als er geen elektronisch adres is (b). Voor een aanvraag
kwam dit in de plaats van art. 4:3a. -/
@[artikel "2:17" 1]
def art2_17_lid1_bevestigen (i : InkomendBericht) (zichtbaarInZelfdeSysteem adresBekend : Bool) : Bool :=
  i.rechtOpElektronisch && i.opAangewezenWijze && i.voldoetAanNadereEisen && !zichtbaarInZelfdeSysteem && adresBekend

/-- Voor elk juist verzonden bericht in een procedure is er een bevestiging, dus ook voor een ingebrekestelling of een
bezwaarschrift; voor een losse vraag niet. -/
theorem art2_17_lid1_soort (s : Berichtsoort) : art2_17_lid1_bevestigen { soort := s } false true = (s != .ander) := by
  cases s <;> rfl

/-- Art. 2:17 lid 2: voert iemand gegevens rechtstreeks in een systeem van het bestuursorgaan in, dan krijgt hij die gegevens
op een voldoende betrouwbare en vertrouwelijke manier ter beschikking. -/
@[artikel "2:17" 2]
def art2_17_lid2_voldaan (rechtstreeksIngevoerd terBeschikkingGesteld betrouwbaarEnVertrouwelijk : Bool) : Bool :=
  !rechtstreeksIngevoerd || (terBeschikkingGesteld && betrouwbaarEnVertrouwelijk)

/-- Een ontvangstbevestiging zonder de ingevulde gegevens is bij een webformulier niet genoeg. -/
theorem art2_17_lid2_webformulier (b : Bool) : art2_17_lid2_voldaan true false b = false := rfl

/-! ## Ondertekening (art. 2:18) -/

/-- De soorten elektronische handtekening van art. 3 onder 10, 11 en 12 van Verordening (EU) nr. 910/2014. Elke soort is
ook een handtekening van de vorige soort. -/
@[artikel "2:18" 2]
inductive Handtekeningsoort where
  | elektronisch
  | geavanceerd
  | gekwalificeerd
  deriving DecidableEq, Repr

vereist VerordeningEIDAS art "3" voor Handtekeningsoort omdat "lid 2: onderdelen 10, 11 en 12"

/-- `s` is ook een handtekening van de soort `eis`. -/
@[artikel "2:18" 2]
def Handtekeningsoort.voldoetAan (s eis : Handtekeningsoort) : Bool := eis.ctorIdx ≤ s.ctorIdx

/-- Een wettelijk voorschrift over de elektronische handtekening (art. 2:18 lid 2). -/
@[artikel "2:18" 2]
structure Handtekeningvoorschrift where
  soort : Handtekeningsoort
  /-- De veiligheid en betrouwbaarheid van het bericht en het doel ervan maken het voorschrift noodzakelijk. -/
  noodzakelijk : Bool
  aanvullendeEisen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:18 lid 2: zo'n voorschrift is toegestaan. Aanvullende eisen kunnen niet bij een geavanceerde of
gekwalificeerde handtekening. -/
@[artikel "2:18" 2]
def art2_18_lid2_toegestaan (v : Handtekeningvoorschrift) : Bool :=
  v.noodzakelijk && (!v.aanvullendeEisen || v.soort == .elektronisch)

/-- Art. 2:18: aan het vereiste van ondertekening is voldaan. `betrouwbaar` is lid 1: de gebruikte methode is voldoende
betrouwbaar, gelet op aard, inhoud en doel. Geldt een voorschrift van lid 2, dan moet de soort kloppen en aan
aanvullende eisen zijn voldaan. -/
@[artikel "2:18" 1, artikel "2:18" 2]
def art2_18_ondertekend (betrouwbaar : Bool) (s : Handtekeningsoort)
    (voorschrift : Option Handtekeningvoorschrift := none) (aanvullendVoldaan : Bool := true) : Bool :=
  betrouwbaar && voorschrift.all fun v => s.voldoetAan v.soort && (!v.aanvullendeEisen || aanvullendVoldaan)

/-- Een gekwalificeerde handtekening voldoet aan elk toegestaan voorschrift voor een geavanceerde of gekwalificeerde. -/
theorem art2_18_gekwalificeerdVoldoet (v : Handtekeningvoorschrift) (a : Bool) (h : v.soort ≠ .elektronisch)
    (ht : art2_18_lid2_toegestaan v = true) : art2_18_ondertekend true .gekwalificeerd (some v) a = true := by
  cases v with
  | mk s n e => cases s <;> cases n <;> cases e <;> cases a <;> first | exact absurd rfl h | rfl | cases ht

/-! ## Tijdstip van verzending en ontvangst (art. 2:19 en 2:20) -/

/-- De weg die een bericht van een bestuursorgaan aflegt (art. 2:19). `T` is het soort tijdstip. -/
@[artikel "2:19"]
inductive Verzendweg (T : Type) where
  /-- Onder a: het bereikt een systeem waarvoor geen bestuursorgaan verantwoordelijk is. -/
  | anderSysteem (bereikt : T)
  /-- Onder b: het bericht wordt toegankelijk voor de geadresseerde in een systeem waartoe hij toegang heeft. -/
  | systeemMetToegang (toegankelijk : T)
  /-- Onder c: het staat in de voorziening van de Wet digitale overheid en in een andere. -/
  | beide (wetDigitaleOverheid andere : T)
  deriving DecidableEq, Repr

/-- Art. 2:19: het tijdstip waarop een bericht door een bestuursorgaan is verzonden. -/
@[artikel "2:19"]
def art2_19_verzonden {T : Type} : Verzendweg T → T
  | .anderSysteem t | .systeemMetToegang t => t
  | .beide wdo _ => wdo

/-- Kennisgeving en verzendtijdstip volgen dezelfde voorziening: staat een bericht in beide, dan telt voor allebei die van
de Wet digitale overheid (art. 2:10 lid 3 en 2:19 onder c), ook als het in de andere eerder te lezen was. -/
theorem art2_19_zelfdeVoorziening {T : Type} (w a : T) :
    art2_19_verzonden (.beide w a) = w ∧
      art2_10_lid3_kennisgevingOver [.andere, .wetDigitaleOverheid] = [.wetDigitaleOverheid] := ⟨rfl, by decide⟩

/-- Art. 2:11 lid 3: moest het bericht opnieuw worden verzonden, dan telt de tweede verzending. -/
@[artikel "2:11" 3]
def art2_11_lid3_verzonden {T : Type} (eerste : Verzendweg T) (tweede : Option (Verzendweg T)) : T :=
  art2_19_verzonden (tweede.getD eerste)

/-- **Een mislukte bezorging kost de burger geen bezwaartijd.** De laatste dag voor bezwaar hangt alleen af van de tweede
verzending (art. 2:11 lid 3 en 6:8 lid 1). -/
theorem art2_11_lid3_bezwaartermijn (eerste tweede : Verzendweg Dag) :
    art6_8_laatsteDag (art2_11_lid3_verzonden eerste (some tweede)) = art6_8_laatsteDag (art2_19_verzonden tweede) := rfl

/-- Art. 2:20: een bericht aan een bestuursorgaan is ontvangen zodra het diens systeem of een ander aangewezen systeem
heeft bereikt, of anders elektronisch toegankelijk wordt. Wanneer iemand het opent, doet er niet toe. Zo wordt een
bezwaarschrift een `Indiening` voor art. 6:9, zonder terpostbezorging. -/
@[artikel "2:20"]
def art2_20_indiening (bereiktOfToegankelijk : Dag) : Indiening := { ontvangen := bereiktOfToegankelijk }

/-- Voor een elektronisch bezwaarschrift geldt de extra week van art. 6:9 lid 2 niet: het moet het systeem uiterlijk op de
laatste dag hebben bereikt. -/
theorem art2_20_geenExtraWeek (laatsteDag bereikt : Dag) :
    art6_9_tijdig laatsteDag (art2_20_indiening bereikt) = decide (bereikt ≤ laatsteDag) := by
  simp [art6_9_tijdig, art2_20_indiening]
  rfl

/-! ## Wettelijke termijnen (art. 2:21–2:24) -/

/-- Art. 2:21 lid 1 en 2: de laatste dag na een verlenging wegens verminderde bereikbaarheid. `verlenging` is wat het
bestuursorgaan zo spoedig mogelijk heeft meegedeeld; zonder verminderde bereikbaarheid mag het niet verlengen. -/
@[artikel "2:21" 1, artikel "2:21" 2]
def art2_21_laatsteDag (laatsteDag : Dag) (verminderdBereikbaar : Bool) (verlenging : Option Nat) : Dag :=
  if verminderdBereikbaar then laatsteDag + verlenging.getD 0 else laatsteDag

/-- Verlengen kan alleen in het voordeel van de indiener. -/
theorem art2_21_nooitKorter (l : Dag) (b : Bool) (v : Option Nat) : l ≤ art2_21_laatsteDag l b v := by
  unfold art2_21_laatsteDag; split
  · exact Nat.le_add_right _ _
  · exact Nat.le_refl _

/-- Art. 2:21 lid 3: was de aangewezen weg vóór het einde van de termijn `dagenOnbereikbaar` dagen dicht, dan wordt een
overschrijding niet tegengeworpen als de afzender niet in verzuim is. Voor de duur van de storing is hij dat nooit.
Dat laatste is gelezen als: evenveel dagen extra na de laatste dag. Of hij daarna nog een goede reden heeft
(`nietInVerzuim`), is een oordeel. -/
@[artikel "2:21" 3]
def art2_21_lid3_nietTegengeworpen (laatsteDag ontvangen : Dag) (dagenOnbereikbaar : Nat) (nietInVerzuim : Bool) : Bool :=
  decide (0 < dagenOnbereikbaar) && (decide (ontvangen ≤ laatsteDag + dagenOnbereikbaar) || nietInVerzuim)

/-- Wat art. 2:21 lid 3 toevoegt aan art. 6:11: na een storing van `n` dagen is een bezwaarschrift dat hoogstens `n` dagen te
laat is, altijd verschoonbaar. Het bestuursorgaan hoeft geen verwijt te onderzoeken. -/
theorem art2_21_lid3_zonderOordeel (l o : Dag) (n : Nat) (hn : 0 < n) (h : o ≤ l + n) :
    art6_11_termijnGeenBeletsel l (art2_20_indiening o) (art2_21_lid3_nietTegengeworpen l o n false) = true := by
  simp [art6_11_termijnGeenBeletsel, art2_21_lid3_nietTegengeworpen, hn, h]

/-- Art. 2:22: een termijn die begon met de verzending van het bericht, wordt de geadresseerde niet tegengeworpen als de
kennisgeving niet is verzonden en hij zich niet had afgemeld (lid 1), of als hij haar niet ontving en niet in verzuim is
(lid 2). -/
@[artikel "2:22" 1, artikel "2:22" 2]
def art2_22_nietTegengeworpen (k : Berichtkennisgeving) (nietInVerzuim : Bool) : Bool :=
  (k.urenNaPlaatsing.isNone && !k.afgemeld) || (!k.ontvangen && nietInVerzuim)

/-- **Een te late kennisgeving is een overtreding zonder gevolg.** Komt zij pas na 48 uur, dan is art. 2:10 lid 1 geschonden,
maar art. 2:22 helpt de geadresseerde niet: zij is wel verzonden en ontvangen. -/
theorem art2_22_teLateKennisgeving (n : Nat) (h : 48 < n) (v : Bool) :
    art2_10_lid1_nageleefd { inSysteemGeplaatst := true, urenNaPlaatsing := some n } = false ∧
      art2_22_nietTegengeworpen { inSysteemGeplaatst := true, urenNaPlaatsing := some n } v = false := by
  simp [art2_10_lid1_nageleefd, art2_22_nietTegengeworpen]; omega

/-- Art. 2:23: kon de afzender menen dat hij het bericht zo kon indienen, dan schuift de laatste dag op met de tijd tussen
ontvangst en de reactie van art. 2:16 lid 1, en met ten minste één werkdag. -/
@[artikel "2:23"]
def art2_23_laatsteDag (laatsteDag ontvangen reactie : Dag) (konDatMenen : Bool) : Dag :=
  if konDatMenen then max (laatsteDag + (reactie - ontvangen)) (AlgemeneTermijnenwet.verschuif (laatsteDag + 1))
  else laatsteDag

/-- Ook bij een reactie op dezelfde dag houdt de afzender tijd over om het bericht alsnog goed te sturen. -/
theorem art2_23_minstensEenDag (l o r : Dag) : l < art2_23_laatsteDag l o r true := by
  have h := (AlgemeneTermijnenwet.eersteVanaf_grens AlgemeneTermijnenwet.teltMee AlgemeneTermijnenwet.zoekruimte (l + 1)).1
  exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_le h) (Nat.le_max_right _ _)

set_option maxRecDepth 8000 in
/-- Een termijn die op vrijdag 13 februari 2026 eindigt, met een reactie op dezelfde dag: de afzender heeft tot en met
maandag. -/
example : let vrijdag := Datum.nr ⟨2026, 2, 13⟩
    Kalender.datumVan (art2_23_laatsteDag vrijdag vrijdag vrijdag true) = ⟨2026, 2, 16⟩ := by decide

/-- Art. 2:24: het begin van de behandeltermijn als het bestuursorgaan het bericht intern moest doorgeleiden (art. 2:16
lid 1 onder a). Alleen met een onverwijlde mededeling telt de dag van doorgeleiding; anders blijft het de ontvangst. -/
@[artikel "2:24"]
def art2_24_beginpunt (ontvangen doorgeleid : Dag) (onverwijldMeegedeeld : Bool) : Dag :=
  if onverwijldMeegedeeld then doorgeleid else ontvangen

/-- Een orgaan dat zwijgt over de doorgeleiding, wint geen tijd. -/
theorem art2_24_zonderMededeling (o d : Dag) : art2_24_beginpunt o d false = o := rfl

/-! ## Bewijslast, afwijking en bewaren (art. 2:25–2:27) -/

/-- Waarover bij berichtenverkeer in een systeem onenigheid kan ontstaan (art. 2:25). -/
@[artikel "2:25"]
inductive Berichtgeschil where
  /-- Is een bericht aan het bestuursorgaan ontvangen? -/
  | ontvangstDoorBestuursorgaan
  /-- Is een bericht aan de geadresseerde verzonden? -/
  | verzendingAanGeadresseerde
  /-- Heeft de geadresseerde het bericht gezien? -/
  | kennisneming
  /-- Is een bericht dat de geadresseerde kreeg, ook volledig? Art. 2:25 noemt dit niet. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:25: rust de bewijslast op het bestuursorgaan? Alleen als het een systeem gebruikt waartoe de geadresseerde
toegang heeft. -/
@[artikel "2:25"]
def art2_25_bewijslastBestuursorgaan (systeemMetToegang : Bool) (g : Berichtgeschil) : Bool :=
  systeemMetToegang && g != .anders

/-- De verdeling hangt aan het systeem, niet aan wie het bericht stuurde: ook de ontvangst van een bericht van de burger
moet het bestuursorgaan bewijzen. Bij gewone e-mail geldt dit artikel niet. -/
theorem art2_25_ontvangst (s : Bool) : art2_25_bewijslastBestuursorgaan s .ontvangstDoorBestuursorgaan = s := by
  cases s <;> rfl

/-- Een algemene maatregel van bestuur die tijdelijk van deze afdeling afwijkt (art. 2:26). -/
@[artikel "2:26"]
structure TijdelijkeAfwijking where
  /-- Lid 1: nodig wegens nieuwe technische ontwikkelingen. -/
  nodig : Bool
  wijktAfVanWaarborgen : Bool
  gelijkwaardigAlternatief : Bool := false
  /-- Lid 2: geregeld is waarvan, door wie, op welke wijze en hoe lang wordt afgeweken. -/
  allesGeregeld : Bool
  /-- Lid 3: de dag waarop het ontwerp aan beide Kamers is overgelegd. -/
  overgelegd : Dag
  voordracht : Dag
  /-- Lid 2: de laatste dag van de afwijking. -/
  einde : Dag
  /-- Lid 4: de dag waarop het verslag naar de Staten-Generaal ging. -/
  verslag : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:26 lid 1–3: de maatregel mocht zo worden voorgedragen. -/
@[artikel "2:26" 1, artikel "2:26" 2, artikel "2:26" 3]
def TijdelijkeAfwijking.toegestaan (t : TijdelijkeAfwijking) : Bool :=
  t.nodig && (!t.wijktAfVanWaarborgen || t.gelijkwaardigAlternatief) && t.allesGeregeld &&
    decide (t.overgelegd + weken 4 ≤ t.voordracht)

/-- Een waarborg voor de burger kan niet zonder vervanging verdwijnen. -/
theorem TijdelijkeAfwijking.waarborg (t : TijdelijkeAfwijking) (h : t.toegestaan = true)
    (hw : t.wijktAfVanWaarborgen = true) : t.gelijkwaardigAlternatief = true := by
  simp [toegestaan, hw] at h; exact h.1.1.2

/-- Art. 2:26 lid 4: het verslag is er ten minste twaalf maanden voor het einde. -/
@[artikel "2:26" 4]
def TijdelijkeAfwijking.verslagOpTijd (t : TijdelijkeAfwijking) : Bool :=
  t.verslag.any fun v => decide (Kalender.maandenLater v 12 ≤ t.einde)

/-- Zonder verslag is aan lid 4 niet voldaan. -/
theorem TijdelijkeAfwijking.verslagNodig (t : TijdelijkeAfwijking) (h : t.verslag = none) : t.verslagOpTijd = false := by
  simp [verslagOpTijd, h]

/-- Art. 2:27: een ministeriële regeling kan een kortste en langste bewaartermijn geven voor berichten die zijn verzonden via
de voorziening van de Wet digitale overheid. Hier: mag een bericht op deze leeftijd (in dagen) worden vernietigd, en
moet dat? Voor andere systemen geeft het artikel geen grondslag. -/
@[artikel "2:27"]
def art2_27_vernietigen (v : Berichtvoorziening) (tenMinste tenHoogste leeftijd : Nat) : Option (Bool × Bool) :=
  match v with
  | .wetDigitaleOverheid => some (decide (tenMinste ≤ leeftijd), decide (tenHoogste < leeftijd))
  | .andere => none

/-- Klopt de regeling (de kortste termijn is niet langer dan de langste), dan moet nooit worden vernietigd wat nog moet
worden bewaard. -/
theorem art2_27_geenTegenspraak (a b l : Nat) (h : a ≤ b) (mag : Bool)
    (hv : art2_27_vernietigen .wetDigitaleOverheid a b l = some (mag, true)) : mag = true := by
  simp [art2_27_vernietigen] at hv
  rw [← hv.1]; exact decide_eq_true (by omega)

end Wetgeving.Awb
