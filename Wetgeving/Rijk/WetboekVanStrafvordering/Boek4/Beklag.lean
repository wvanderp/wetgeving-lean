import Wetgeving.Rijk.WetboekVanStrafvordering.Boek3.Beschikkingen

/-!
# Wetboek van Strafvordering, Boek 4, titel IX: beklag (art. 552a–552g)

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Waarover belanghebbenden zich kunnen beklagen (art. 552a lid 1 en 2). -/
@[artikel "552a" 1, artikel "552a" 2]
inductive Beklagonderwerp where
  | inbeslagneming
  | gebruikVoorwerp
  | uitblijvenTeruggave
  /-- Art. 116 lid 4. -/
  | kennisgevingBewaring
  | vorderingGegevens
  /-- Bevel tot toegang of ontsleuteling. -/
  | toegangGegevens
  | kennisnemingGegevens
  | bewaringGegevens
  /-- Art. 125o en 126cc lid 5. -/
  | ontoegankelijkmaking
  /-- Art. 125p. -/
  | ontoegankelijkheidsbevel
  /-- Lid 2. -/
  | vernietigingGegevens
  deriving DecidableEq, Repr

/-- De stand van de zaak bij het klaagschrift (art. 552a lid 3 en 4). -/
@[artikel "552a" 3, artikel "552a" 4]
inductive Beklagstand where
  /-- Vervolging loopt nog. -/
  | vervolgd
  /-- De vervolgde zaak eindigde op deze dag. -/
  | geeindigd (dag : Dag)
  /-- Geen vervolging; de dag van inbeslagneming of kennisneming. -/
  | nietVervolgd (beslag : Dag)
  deriving DecidableEq, Repr

/-- **Art. 552a lid 3 en 4: is het klaagschrift op tijd?** Tot drie maanden na het einde van de zaak, of zonder vervolging tot twee jaar na het beslag.
Een maand is dertig dagen (art. 136); twee jaar lopen van datum tot datum, zonder verlenging als de laatste dag vrij is (art. 4 Algemene termijnenwet). -/
@[artikel "552a" 3, artikel "552a" 4]
def Beklagstand.opTijd (ingediend : Dag) : Beklagstand → Bool
  | .vervolgd => true
  | .geeindigd dag => decide (ingediend < dag + art136_maand 3)
  | .nietVervolgd beslag => decide (ingediend ≤ Kalender.jarenLater beslag 2)

/-- **Wie twee jaar wacht tot de politie iets doet met zijn beslagen auto, is zijn beklagrecht kwijt**, ook als er dan nog geen vervolging is en het
beslag voortduurt. -/
theorem art552a_tweeJaar :
    (Beklagstand.nietVervolgd (Datum.nr ⟨2026, 3, 2⟩)).opTijd (Datum.nr ⟨2028, 3, 2⟩) = true ∧
      (Beklagstand.nietVervolgd (Datum.nr ⟨2026, 3, 2⟩)).opTijd (Datum.nr ⟨2028, 3, 3⟩) = false := by decide +kernel

/-- Art. 552a lid 5–7: de beslagene en andere belanghebbenden worden ingelicht en kunnen meedoen; de raadkamer zit in het openbaar. Wie geen verdachte is
kan elektronisch klagen. -/
@[artikel "552a" 5, artikel "552a" 6, artikel "552a" 7]
def art552a_elektronisch (verdachteOfVeroordeelde : Bool) : Bool := !verdachteOfVeroordeelde

/-- Art. 552a lid 1, 8 en 9: hoe lang het gerecht heeft, in dagen: dertig bij een geheimhouder of buitenlands rechtshulpverzoek; verder geen vaste
termijn. -/
@[artikel "552a" 1, artikel "552a" 8, artikel "552a" 9]
def art552a_beslistermijn (geheimhouder rechtshulp : Bool) : Option Nat := if geheimhouder || rechtshulp then some 30 else none

/-- Art. 552a lid 10 en 11: gegrond: de last die daarbij hoort. -/
@[artikel "552a" 10, artikel "552a" 11]
def art552a_last (gegrond : Bool) : Bool := gegrond

/-- Art. 552ab: beklag van een derde over een strafbeschikking of schikking die zijn voorwerp raakt, binnen drie maanden nadat eraan is voldaan of hij het
wist, als de officier niet teruggeeft of vergoedt. -/
@[artikel "552ab" 1, artikel "552ab" 2, artikel "552ab" 3, artikel "552ab" 4]
def art552ab_ontvankelijk (doorVerdachte eigenVoorwerp geweigerd : Bool) (voldaanOfBekend ingediend : Dag) : Bool :=
  !doorVerdachte && eigenVoorwerp && geweigerd && tijdig voldaanOfBekend (art136_maand 3) ingediend

/-- Art. 552b: beklag van een derde over verbeurdverklaring of onttrekking, binnen drie maanden nadat zij uitvoerbaar werd, tenzij de geschatte waarde is
betaald of vervangende straf is uitgezeten. -/
@[artikel "552b" 1, artikel "552b" 2, artikel "552b" 3, artikel "552b" 4, artikel "552b" 5]
def art552b_ontvankelijk (doorVerdachte waardeBetaaldOfVervangend : Bool) (uitvoerbaar ingediend : Dag) : Bool :=
  !doorVerdachte && !waardeBetaaldOfVervangend && tijdig uitvoerbaar (art136_maand 3) ingediend

/-- **Een eigenaar die pas na drie maanden hoort dat zijn auto verbeurd is verklaard, is te laat**: de termijn loopt vanaf de uitvoerbaarheid, niet vanaf
zijn bekendheid. Bij een strafbeschikking (art. 552ab) telt de bekendheid wel. -/
theorem art552b_onbekend (u : Nat) (i : Nat) (h : i > uitersteDag u (art136_maand 3)) : art552b_ontvankelijk false false u i = false := by
  have : ¬ i ≤ uitersteDag u (art136_maand 3) := Nat.not_le.mpr h
  simp [art552b_ontvankelijk, tijdig, this]

/-- Art. 552c en 552ca: geschillen over conservatoir beslag (art. 94d) gaan naar de burgerlijke rechter; het openbaar ministerie zoekt de rechthebbende
en wijst belanghebbenden op hun rechten. -/
@[artikel "552c", artikel "552ca" 1, artikel "552ca" 2, artikel "552ca" 3]
def art552c_burgerlijkeRechter (overArt94d : Bool) : Bool := overArt94d

/-- Art. 552d lid 1 en 2: cassatie binnen veertien dagen, voor de klager vanaf de betekening. Hoger beroep is er niet. -/
@[artikel "552d" 1, artikel "552d" 2]
def art552d_cassatieTot (dagtekening betekening : Dag) (doorKlager : Bool) : Dag := uitersteDag (if doorKlager then betekening else dagtekening) 14

/-- Art. 552d lid 3 en 4: bij een geheimhouder of rechtshulpverzoek is de schriftuurtermijn veertien dagen in plaats van een maand, en beslist de Hoge Raad
binnen negentig dagen. -/
@[artikel "552d" 3, artikel "552d" 4]
def art552d_schriftuurTot (aangezegd : Dag) (geheimhouder rechtshulp : Bool) : Dag :=
  if geheimhouder || rechtshulp then uitersteDag aangezegd 14 else art447_schriftuurTot aangezegd

/-- Art. 552e: teruggave gaat volgens art. 119; na een geldelijke tegemoetkoming pas als die is terugbetaald. -/
@[artikel "552e" 1, artikel "552e" 2]
def art552e_teruggeven (tegemoetkoming terugbetaald : Bool) : Bool := !tegemoetkoming || terugbetaald

/-- Art. 552f en 552fa: onttrekking (art. 36b lid 1 onder 4° Sr) of vernietiging van gegevens bij aparte beschikking, op gemotiveerde vordering, in het
openbaar. Wie hier in cassatie ging of is gehoord, kan niet ook klagen volgens art. 552b. -/
@[artikel "552f" 1, artikel "552f" 2, artikel "552f" 3, artikel "552f" 4, artikel "552f" 5, artikel "552f" 6, artikel "552f" 7,
  artikel "552fa" 1, artikel "552fa" 2, artikel "552fa" 3, artikel "552fa" 4]
def art552f_nogBeklag (gehoordOfInCassatie : Bool) : Bool := !gehoordOfInCassatie

/-- Art. 552g: zolang herroeping kan, wordt een verbeurdverklaard of onttrokken voorwerp bewaard volgens art. 117 en 118. -/
@[artikel "552g"]
def art552g_bewaren (herroepingMogelijk : Bool) : Bool := herroepingMogelijk

end Wetgeving.WetboekVanStrafvordering
