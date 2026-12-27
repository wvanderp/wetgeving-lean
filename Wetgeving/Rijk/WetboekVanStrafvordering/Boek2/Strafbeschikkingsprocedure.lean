import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Strafbeschikking

/-!
# Wetboek van Strafvordering, Boek 2, titel IVa: aanwijzingen, waarborgen, uitreiking en verzet (art. 257a lid 3–8, 257b–257h)

De sancties, de verzettermijn en de onherroepelijkheid staan in `Boek2.Strafbeschikking`.

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (Feitsoort)

/-- De aanwijzingen van een strafbeschikking (art. 257a lid 3 en 8). -/
@[artikel "257a" 3, artikel "257a" 8]
inductive Aanwijzing257a where
  /-- a en b: afstand, uitlevering of betaling van de waarde van voorwerpen. -/
  | voorwerpen (vatbaar : Bool)
  /-- c: ontneming van voordeel. -/
  | ontneming
  /-- d: storting in het schadefonds of bij een slachtofferinstelling, in euro. -/
  | storting (euro : Nat)
  /-- e: gedragsaanwijzing, met een proeftijd in dagen. -/
  | gedrag (proeftijd : Nat)
  /-- Lid 8: zich richten naar de reclassering, voor wie bij het feit achttien tot drieëntwintig was. -/
  | reclassering
  deriving DecidableEq, Repr

/-- Art. 257a lid 3 en 8: mag deze aanwijzing? `maximumBoete`: de hoogste boete voor het feit. -/
@[artikel "257a" 3, artikel "257a" 8]
def Aanwijzing257a.toegestaan (maximumBoete leeftijdBijFeit : Nat) : Aanwijzing257a → Bool
  | .voorwerpen vatbaar => vatbaar
  | .ontneming => true
  | .storting euro => decide (euro ≤ maximumBoete)
  | .gedrag proeftijd => decide (proeftijd ≤ 365)
  | .reclassering => decide (18 ≤ leeftijdBijFeit) && decide (leeftijdBijFeit < 23)

/-- **Reclasseringstoezicht als zelfstandige aanwijzing is er alleen voor jongvolwassenen**; voor een oudere moet het een gedragsaanwijzing zijn. -/
theorem art257a_lid8_ouder (b l : Nat) (h : 23 ≤ l) : Aanwijzing257a.reclassering.toegestaan b l = false := by
  simp only [Aanwijzing257a.toegestaan, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

/-- Wat voor strafbeschikking het is, voor de waarborgen van art. 257a lid 4 en 257c. -/
structure Beschikkingsinhoud where
  sancties : List Art257a_Sanctie
  aanwijzingen : List Aanwijzing257a := []
  deriving DecidableEq, Repr

def Beschikkingsinhoud.taakstraf (b : Beschikkingsinhoud) : Bool := b.sancties.any fun | .taakstraf _ => true | _ => false
def Beschikkingsinhoud.rijontzegging (b : Beschikkingsinhoud) : Bool := b.sancties.any fun | .rijontzegging _ => true | _ => false
def Beschikkingsinhoud.gedragsaanwijzing (b : Beschikkingsinhoud) : Bool :=
  b.aanwijzingen.any fun | .gedrag _ | .reclassering => true | _ => false

/-- De boete en de schadevergoedingsmaatregel samen, in euro (art. 257c lid 2 en 257d lid 4). -/
def Beschikkingsinhoud.betaling (b : Beschikkingsinhoud) : Nat :=
  (b.sancties.map fun | .geldboete e | .betalingTenBehoeveVanSlachtoffer e => e | _ => 0).sum

/-- Art. 257a lid 4, 5 en 8: medewerking aan identificatie is nodig bij een taakstraf en gedragsaanwijzing; de identiteit wordt bij de uitvoering
opnieuw vastgesteld. -/
@[artikel "257a" 4, artikel "257a" 5, artikel "257a" 8]
def Beschikkingsinhoud.identificatieNodig (b : Beschikkingsinhoud) : Bool := b.taakstraf || b.gedragsaanwijzing

/-- De vermeldingen van art. 257a lid 6. -/
@[artikel "257a" 6]
structure Vermeldingen257a where
  naamEnAdres : Bool
  feitTijdPlaats : Bool
  strafbaarFeit : Bool
  sanctiesEnAanwijzingen : Bool
  dag : Bool
  wijzeVerzet : Bool
  wijzeTenuitvoerlegging : Bool
  deriving DecidableEq, Repr

@[artikel "257a" 6]
def Vermeldingen257a.volledig (v : Vermeldingen257a) : Bool :=
  v.naamEnAdres && v.feitTijdPlaats && v.strafbaarFeit && v.sanctiesEnAanwijzingen && v.dag && v.wijzeVerzet && v.wijzeTenuitvoerlegging

/-- Art. 257a lid 7: vertalen? Bij een misdrijf uit zichzelf, bij een overtreding op verzoek. -/
@[artikel "257a" 7]
def art257a_lid7_vertaald (soort : Feitsoort) (beheerstNederlandsOnvoldoende verzoek : Bool) : Bool :=
  beheerstNederlandsOnvoldoende && (soort == .misdrijf || verzoek)

/-! ## Wie de strafbeschikking uitvaardigt (art. 257b en 257ba) -/

/-- Wie een strafbeschikking uitvaardigt. -/
@[artikel "257b" 1, artikel "257b" 2, artikel "257ba" 1]
inductive Uitvaardiger where
  | officier
  /-- Een bij AMvB aangewezen opsporingsambtenaar; `zaakAangewezen`: de zaak staat in de AMvB. -/
  | opsporingsambtenaar (zaakAangewezen : Bool)
  /-- Een bij AMvB aangewezen lichaam of persoon met een publieke taak; `binnenGrenzen`: binnen de grenzen van de AMvB. -/
  | lichaam (binnenGrenzen : Bool)
  deriving DecidableEq, Repr

/-- Art. 257a lid 1, 257b lid 1–2 en 257ba lid 1: is hij bevoegd? Allen volgen richtlijnen van het College (art. 257b lid 3, 257ba lid 2 en 3). -/
@[artikel "257a" 1, artikel "257b" 1, artikel "257b" 2, artikel "257b" 3, artikel "257ba" 1, artikel "257ba" 2, artikel "257ba" 3]
def Uitvaardiger.bevoegd (soort : Feitsoort) (maximumMaanden leeftijd : Nat) (eenvoudig : Bool) (b : Beschikkingsinhoud) : Uitvaardiger → Bool
  | .officier => art257a_lid1_mogelijk soort maximumMaanden
  | .opsporingsambtenaar aangewezen =>
      aangewezen && art257a_lid1_mogelijk soort maximumMaanden && b.aanwijzingen.isEmpty &&
        b.sancties.all (fun
          | .geldboete e => soort == .overtreding || (eenvoudig && decide (18 ≤ leeftijd) && decide (e ≤ 350))
          | _ => false)
  | .lichaam binnenGrenzen => binnenGrenzen && art257a_lid1_mogelijk soort maximumMaanden

/-- **Een politieagent kan een minderjarige voor een misdrijf nooit een strafbeschikking met boete geven**; voor een overtreding wel, zonder
bedrag in de wet. -/
theorem art257b_minderjarige (m l e : Nat) (a ev : Bool) (h : l < 18) :
    (Uitvaardiger.opsporingsambtenaar a).bevoegd .misdrijf m l ev { sancties := [.geldboete e] } = false := by
  have : ¬ 18 ≤ l := by omega
  simp [Uitvaardiger.bevoegd, this]

/-! ## Horen (art. 257c) -/

/-- Het horen vooraf. -/
@[artikel "257c" 1, artikel "257c" 2]
structure Horen257c where
  gehoord : Bool := false
  /-- Lid 1: hij verklaarde bereid te zijn. -/
  bereid : Bool := false
  /-- Lid 1: gewezen op toevoeging van een raadsman. -/
  gewezenOpRaadsman : Bool := false
  bijgestaanDoorRaadsman : Bool := false
  deriving DecidableEq, Repr

/-- Art. 257c lid 2: is bijstand door een raadsman vereist? Boete en schadevergoeding, los of samen, boven € 2000. -/
@[artikel "257c" 2]
def art257c_raadsmanVereist (betaling : Nat) : Bool := decide (2000 < betaling)

/-- Art. 257c lid 1: moet de verdachte zich bereid verklaren? -/
@[artikel "257c" 1]
def Beschikkingsinhoud.bereidheidVereist (b : Beschikkingsinhoud) : Bool := b.taakstraf || b.rijontzegging || b.gedragsaanwijzing

/-- Art. 257c lid 1 en 2: zijn de waarborgen in acht genomen? Van het horen komt een verslag (lid 3). -/
@[artikel "257c" 1, artikel "257c" 2, artikel "257c" 3]
def Beschikkingsinhoud.gehoordInOrde (b : Beschikkingsinhoud) (h : Horen257c) : Bool :=
  (!b.bereidheidVereist || (h.gehoord && h.bereid && h.gewezenOpRaadsman)) &&
    (!art257c_raadsmanVereist b.betaling || (h.gehoord && h.bijgestaanDoorRaadsman))

/-- **Een boete van € 2000 mag zonder een woord met de verdachte**; bij € 2001 moet er een raadsman naast hem zitten. -/
theorem art257c_grens : ({ sancties := [.geldboete 2000] } : Beschikkingsinhoud).gehoordInOrde {} = true ∧
    ({ sancties := [.geldboete 2001] } : Beschikkingsinhoud).gehoordInOrde { gehoord := true, bereid := true, gewezenOpRaadsman := true } = false := by
  decide

/-- **Een taakstraf van een uur vraagt een bereidverklaring, een hoge boete niet.** Ook de storting in het schadefonds en de ontneming (art. 257a
lid 3 onder c en d) tellen niet mee voor de grens van € 2000. -/
theorem art257c_stortingTeltNiet (e : Nat) :
    ({ sancties := [], aanwijzingen := [.storting e, .ontneming] } : Beschikkingsinhoud).gehoordInOrde {} = true := by
  simp [Beschikkingsinhoud.gehoordInOrde, Beschikkingsinhoud.bereidheidVereist, Beschikkingsinhoud.taakstraf, Beschikkingsinhoud.rijontzegging,
    Beschikkingsinhoud.gedragsaanwijzing, Beschikkingsinhoud.betaling, art257c_raadsmanVereist]

/-- Art. 257c lid 4: een aankondiging uitreiken mag altijd; achterlaten in of aan het voertuig alleen bij een overtreding met een motorrijtuig.
Nadere voorwaarden kunnen bij AMvB (lid 5). -/
@[artikel "257c" 4, artikel "257c" 5]
def art257c_aankondigingAchterlaten (soort : Feitsoort) (metMotorrijtuig : Bool) : Bool := soort == .overtreding && metMotorrijtuig

/-! ## Uitreiking en toezending (art. 257d) -/

/-- Hoe het afschrift de verdachte bereikt. -/
@[artikel "257d" 1, artikel "257d" 3]
inductive Uitreiking257d where
  | inPersoon
  /-- Hij weigert het aan te nemen. -/
  | geweigerd
  /-- Rechtspersoon e.d.: aan bestuurder, vennoot, boekhouder of gemachtigde. -/
  | vertegenwoordiger
  | toegezonden
  deriving DecidableEq, Repr

/-- Art. 257d lid 1–3: geldt dit als uitreiking in persoon, zodat de veertien dagen lopen? Anders wordt het afschrift gestuurd naar het adres uit de
basisregistratie en naar een adres dat bij het eerste verhoor is opgegeven. -/
@[artikel "257d" 1, artikel "257d" 2, artikel "257d" 3]
def Uitreiking257d.alsInPersoon : Uitreiking257d → Bool
  | .inPersoon | .geweigerd | .vertegenwoordiger => true
  | .toegezonden => false

/-- Art. 257d lid 4: is aangetekend of elektronisch verzenden nodig? -/
@[artikel "257d" 4]
def art257d_aangetekend (betaling : Nat) : Bool := decide (2000 < betaling)

/-- Art. 257d lid 5: het slachtoffer krijgt van de minister een afschrift als het daarom bij de officier vroeg; een belanghebbende die de officier kent altijd. -/
@[artikel "257d" 5]
def art257d_afschriftSlachtoffer (verzoek bekendeBelanghebbende : Bool) : Bool := verzoek || bekendeBelanghebbende

/-! ## Verzet (art. 257e lid 2–9 en 257f) -/

/-- Wie verzet doet en hoe (art. 257e lid 3 en 4). -/
@[artikel "257e" 3, artikel "257e" 4]
inductive Verzetwijze where
  | opParket
  /-- Een ondertekende brief, op papier of via de aangewezen elektronische voorziening. -/
  | brief
  deriving DecidableEq, Repr

inductive Verzetdoener where
  | verdachte
  | gemachtigdAdvocaat
  | schriftelijkGemachtigde
  deriving DecidableEq, Repr

/-- Art. 257e lid 3: een gemachtigde die geen advocaat is, moet naar het parket komen. Een verkeerd parket zendt door (lid 2); van het verzet komt een
akte, een register en een aantekening van de ontvangst (lid 4, 6 en 7). -/
@[artikel "257e" 2, artikel "257e" 3, artikel "257e" 4, artikel "257e" 6, artikel "257e" 7]
def Verzetwijze.openVoor : Verzetwijze → Verzetdoener → Bool
  | .opParket, _ => true
  | .brief, d => d != .schriftelijkGemachtigde

/-- Art. 257e lid 5: de naam en een aanduiding of kopie van de strafbeschikking; bezwaren opgeven mag, maar hoeft niet. -/
@[artikel "257e" 5]
def art257e_lid5_vereisten (naam aanduidingOfKopie : Bool) : Bool := naam && aanduidingOfKopie

/-- Art. 257e lid 8: intrekken kan tot de behandeling op de zitting begint, en is definitief. -/
@[artikel "257e" 8]
def art257e_intrekken (behandelingBegonnen : Bool) : Bool := !behandelingBegonnen

/-- Art. 257e lid 9: mag de officier de strafbeschikking zo wijzigen? Alleen binnen hetzelfde feit. Een lopend verzet geldt ook tegen de gewijzigde,
tenzij de verdachte die vrijwillig voldoet. -/
@[artikel "257e" 9]
def art257e_wijzigen (bevoegdeOfficier zelfdeFeit : Bool) : Bool := bevoegdeOfficier && zelfdeFeit

@[artikel "257e" 9]
def art257e_verzetLoopt (eerderVerzet voldaanAanGewijzigde : Bool) : Bool := eerderVerzet && !voldaanAanGewijzigde

/-- Art. 257f lid 1: tussen betekening van de oproeping en de zitting liggen ten minste tien dagen. -/
@[artikel "257f" 1]
def art257f_oproepingOpTijd (betekend zitting : Dag) : Bool := decide (betekend + 10 < zitting)

/-- Wat de rechter doet als het eerste lid niet is nageleefd (art. 257f lid 2). -/
@[artikel "257f" 2]
inductive Oproepingsgebrek where
  | doorgaan
  | nieuweOproeping
  | schorsing
  deriving DecidableEq, Repr

@[artikel "257f" 2]
def art257f_gebrek (opTijd verschenen uitstelGevraagd : Bool) : Oproepingsgebrek :=
  if opTijd then .doorgaan else if !verschenen then .nieuweOproeping else if uitstelGevraagd then .schorsing else .doorgaan

/-- Hoe de rechter op verzet kan uitkomen (art. 257f lid 4). -/
@[artikel "257f" 4]
inductive Verzetuitspraak where
  | verzetNietOntvankelijk
  /-- Art. 257f lid 3: de oproeping is nietig. -/
  | oproepingNietig
  | omNietOntvankelijk
  | vrijspraak
  | ontslag
  | veroordeling
  deriving DecidableEq, Repr

/-- Art. 257f lid 3 en 4: wordt de strafbeschikking vernietigd? -/
@[artikel "257f" 3, artikel "257f" 4]
def Verzetuitspraak.vernietigt : Verzetuitspraak → Bool
  | .verzetNietOntvankelijk | .oproepingNietig => false
  | .omNietOntvankelijk | .vrijspraak | .ontslag | .veroordeling => true

/-- Art. 257f lid 4: de vereisten van het verzet: tijdig, bevoegd en met de vermeldingen. -/
@[artikel "257f" 4]
def art257f_ontvankelijk (tijdig bevoegd vereistenVoldaan : Bool) : Bool := tijdig && bevoegd && vereistenVoldaan

/-- **Art. 257f lid 4 verwijst een lid te laag.** Het spreekt van "de vereisten van artikel 257e, vierde lid", maar dat lid gaat over de elektronische
indiening. De vereisten (naam en aanduiding) staan sinds de invoeging daarvan in lid 5. Naar de letter is verzet zonder naam dus ontvankelijk. -/
@[verkeerdeVerwijzing in "257f" lid 4, staat "257e" lid 4, bedoeld "257e" lid 5]
theorem art257f_verschovenVerwijzing (viaVoorziening : Bool) (h : viaVoorziening = true) :
    art257f_ontvankelijk true true viaVoorziening = true ∧ art257e_lid5_vereisten false false = false := by
  subst h; decide

/-! ## Openbaarheid (art. 257h) -/

/-- Art. 257h lid 1 en 2: ieder krijgt desgevraagd een afschrift, tenzij de belangen van de bestrafte of genoemde derden zich verzetten; dan kan een
geanonimiseerd afschrift. -/
@[artikel "257h" 1, artikel "257h" 2]
def art257h_volledigAfschrift (belangenVerzettenZich : Bool) : Bool := !belangenVerzettenZich

/-- Art. 257h lid 3: na veertien dagen zonder (geanonimiseerd) afschrift kan de verzoeker klagen. -/
@[artikel "257h" 3]
def art257h_klagenVanaf (verzoek : Dag) : Dag := verzoek + 15

end Wetgeving.WetboekVanStrafvordering
