import Wetgeving.Rijk.Grondwet.H01.SocialeGrondrechten
import Wetgeving.Rijk.Grondwet.H03.Werkwijze

/-!
# Grondwet, art. 90–100: verdragen, oorlog en krijgsmacht

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>
-/

namespace Wetgeving.Grondwet

/-- Art. 90: "De regering bevordert de ontwikkeling van de internationale rechtsorde." Een taak voor de regering, zoals die van
art. 23 lid 1, en niet voor de hele overheid. -/
@[artikel "90"]
def art90_adressaat : Adressaat := .regering

/-! ## Art. 91 en 92: goedkeuring van verdragen -/

/-- Hoe de Staten-Generaal een verdrag hebben goedgekeurd. -/
@[artikel "91"]
inductive Goedkeuring where
  | geen
  | stilzwijgend
  /-- Uitdrukkelijk, met de stemming in elke kamer. -/
  | uitdrukkelijk (tweedeKamer eersteKamer : Stemming)
  deriving DecidableEq, Repr

/-- Een verdrag waaraan het Koninkrijk gebonden wil worden, of dat het wil opzeggen. -/
@[artikel "91"]
structure Verdrag where
  /-- Lid 3: het bevat bepalingen "welke afwijken van de Grondwet dan wel tot zodanig afwijken noodzaken". -/
  wijktAfVanGrondwet : Bool
  /-- Lid 1: een geval waarin volgens de wet geen goedkeuring is vereist. -/
  vrijgesteldBij : Grondslag := .geen
  goedkeuring : Goedkeuring
  deriving DecidableEq, Repr

/-- Art. 91 lid 2 en 3: de goedkeuring is geldig verleend. Wijkt het verdrag af van de Grondwet, dan kunnen de kamers haar
"alleen verlenen met ten minste twee derden"; zwijgen is dan niet genoeg. -/
@[artikel "91" 2, artikel "91" 3]
def art91_goedgekeurd (v : Verdrag) (wetLaatStilzwijgendToe : Bool) : Bool :=
  match v.goedkeuring with
  | .geen => false
  | .stilzwijgend => wetLaatStilzwijgendToe && !v.wijktAfVanGrondwet
  | .uitdrukkelijk t e =>
    if v.wijktAfVanGrondwet then tweederde t && tweederde e else art67_lid2_aangenomen t && art67_lid2_aangenomen e

/-- Art. 91 lid 1: het Koninkrijk kan worden gebonden, of het verdrag opzeggen. -/
@[artikel "91" 1]
def art91_lid1_bindingToegestaan (v : Verdrag) (wetLaatStilzwijgendToe : Bool) : Bool :=
  bijDeWet v.vrijgesteldBij || art91_goedgekeurd v wetLaatStilzwijgendToe

vereist RijkswetGoedkeuringVerdragen art "5" voor art91_goedgekeurd omdat "stilzwijgende goedkeuring na dertig dagen"
vereist RijkswetGoedkeuringVerdragen art "7" voor art91_lid1_bindingToegestaan omdat "gevallen waarin geen goedkeuring is vereist"

/-- Letterlijk gelezen sluit lid 3 niet uit dat de wet ook een verdrag vrijstelt dat van de Grondwet afwijkt: het stelt eisen aan
de goedkeuring, niet aan het achterwege blijven daarvan. Dat gat dicht pas art. 6 en 7 van de Rijkswet goedkeuring en
bekendmaking verdragen (zie `BEVINDINGEN.md`). -/
theorem art91_vrijgesteldAfwijkend :
    art91_lid1_bindingToegestaan ⟨true, .wet, .geen⟩ false = true := rfl

vereist RijkswetGoedkeuringVerdragen art "6" voor art91_vrijgesteldAfwijkend omdat "een afwijkend verdrag vraagt altijd uitdrukkelijke goedkeuring"

/-- Art. 92: bevoegdheden tot wetgeving, bestuur en rechtspraak kunnen "bij of krachtens verdrag" worden opgedragen, "met
inachtneming, zo nodig, van" art. 91 lid 3. -/
@[artikel "92"]
def art92_opdrachtMogelijk (bijOfKrachtensVerdrag : Bool) (v : Verdrag) (stilzwijgend : Bool) : Bool :=
  bijOfKrachtensVerdrag && (!v.wijktAfVanGrondwet || art91_goedgekeurd v stilzwijgend)

/-- Neemt een opdracht het grondwettelijke orgaan een bevoegdheid af, dan gaat een krap aangenomen goedkeuringswet niet ver
genoeg. -/
example : art92_opdrachtMogelijk true ⟨true, .geen, .uitdrukkelijk ⟨150, 150, 76, 74⟩ ⟨75, 75, 50, 25⟩⟩ false = false := by
  decide

/-! ## Art. 93–95 en 120: verdragen, wetten en de rechter -/

/-- Een bepaling van een verdrag of van een besluit van een volkenrechtelijke organisatie. -/
@[artikel "93", artikel "94"]
structure Verdragsbepaling where
  /-- "naar haar inhoud een ieder [kan] verbinden" (open norm). -/
  kanEenIederVerbinden : Bool
  bekendgemaakt : Bool
  deriving DecidableEq, Repr

/-- Art. 93: zulke bepalingen "hebben verbindende kracht nadat zij zijn bekendgemaakt". Een burger kan dus niet worden gebonden
door een verdrag dat hij niet kon kennen. -/
@[artikel "93"]
def art93_verbindt (b : Verdragsbepaling) : Bool := b.kanEenIederVerbinden && b.bekendgemaakt

/-- Een voorschrift dat de rechter moet toepassen. -/
@[artikel "94", artikel "120"]
inductive Voorschrift where
  | grondwetsbepaling
  /-- Een wet in formele zin. -/
  | wet
  /-- Een amvb, ministeriële regeling of verordening. -/
  | lagereRegeling
  | verdrag
  deriving DecidableEq, Repr

/-- Waaraan de rechter toetst. -/
@[artikel "94", artikel "120"]
inductive Toets where
  | aanGrondwet
  | aanVerdragsbepaling (b : Verdragsbepaling)
  deriving DecidableEq, Repr

/-- Art. 94 en 120: mag de rechter het voorschrift aan deze norm toetsen en zo nodig buiten toepassing laten?

* Art. 120: "De rechter treedt niet in de beoordeling van de grondwettigheid van wetten en verdragen." Interpretatiekeuze:
  "wetten" zijn hier wetten in formele zin, zodat lagere regelingen wel aan de Grondwet worden getoetst.
* Art. 94: "wettelijke voorschriften vinden geen toepassing, indien deze toepassing niet verenigbaar is met een ieder verbindende
  bepalingen van verdragen". Dat zijn alle geldende voorschriften, ook de Grondwet zelf. Of een verdrag voor een ander verdrag
  wijkt, regelt art. 94 niet. -/
@[artikel "94", artikel "120"]
def art94_120_magToetsen : Voorschrift → Toets → Bool
  | .lagereRegeling, .aanGrondwet => true
  | _, .aanGrondwet => false
  | .verdrag, .aanVerdragsbepaling _ => false
  | _, .aanVerdragsbepaling b => art93_verbindt b

/-- Een grondrecht helpt bij de rechter tegen een wet alleen langs een verdrag. Dezelfde wet die niet aan de Grondwet mag worden
getoetst, moet wijken voor een een ieder verbindende verdragsbepaling. -/
theorem art120_94_wet (b : Verdragsbepaling) (h : art93_verbindt b = true) :
    art94_120_magToetsen .wet .aanGrondwet = false ∧ art94_120_magToetsen .wet (.aanVerdragsbepaling b) = true := by
  simp [art94_120_magToetsen, h]

/-- Art. 94: past de rechter het voorschrift toe? -/
@[artikel "94"]
def art94_toepassen (v : Voorschrift) (b : Verdragsbepaling) (toepassingVerenigbaar : Bool) : Bool :=
  toepassingVerenigbaar || !art94_120_magToetsen v (.aanVerdragsbepaling b)

/-- Art. 95: "De wet geeft regels omtrent de bekendmaking van verdragen en besluiten van volkenrechtelijke organisaties." -/
@[artikel "95"]
def art95_bekendmaking : Opdracht := ⟨.regelen, true⟩

vereist RijkswetGoedkeuringVerdragen voor art95_bekendmaking omdat "bekendmaking in het Tractatenblad"

/-! ## Art. 96 en 100: oorlog en inzet van de krijgsmacht -/

/-- Art. 96: een oorlogsverklaring, of een verklaring dat een oorlog beëindigd is (lid 4). -/
@[artikel "96"]
structure Oorlogsbesluit where
  /-- Voorafgaande toestemming, met de stemming in de verenigde vergadering. -/
  toestemming : Option (Stemming × Stemming)
  /-- `true`: verklaring dat de oorlog beëindigd is. -/
  beeindiging : Bool := false
  /-- Lid 2: overleg is "ten gevolge van een feitelijk bestaande oorlogstoestand niet mogelijk [...] gebleken". -/
  overlegOnmogelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 96: het besluit mag. Lid 4 verklaart voor het einde van de oorlog alleen "het eerste en het derde lid" van
overeenkomstige toepassing; de uitzondering van lid 2 geldt daar dus niet. -/
@[artikel "96" 1, artikel "96" 2, artikel "96" 3, artikel "96" 4]
def art96_toegestaan (o : Oorlogsbesluit) : Bool :=
  o.toestemming.any (fun (t, e) => art67_lid2_aangenomen (verenigd t e)) || (o.overlegOnmogelijk && !o.beeindiging)

/-- Een oorlog kan zonder de Staten-Generaal beginnen, maar niet zonder hen eindigen. -/
theorem art96_lid4_geenUitzondering :
    art96_toegestaan { toestemming := none, overlegOnmogelijk := true } = true ∧
      art96_toegestaan { toestemming := none, overlegOnmogelijk := true, beeindiging := true } = false := by decide

/-- Een inzet van de krijgsmacht. De dagen zijn dagnummers. -/
@[artikel "100"]
structure Inzet where
  /-- Ter handhaving of bevordering van de internationale rechtsorde, daaronder humanitaire hulp bij gewapend conflict. -/
  voorInternationaleRechtsorde : Bool
  begin_ : Dag
  /-- Dag waarop de regering de Staten-Generaal inlicht. -/
  ingelicht : Option Dag
  /-- Lid 2: dwingende redenen verhinderden inlichtingen vooraf. -/
  dwingendeRedenen : Bool := false
  /-- Lid 2: dan "zo spoedig mogelijk" (open norm). -/
  zoSpoedigMogelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 100: de inlichtingenplicht is nageleefd. -/
@[artikel "100" 1, artikel "100" 2]
def art100_nageleefd (i : Inzet) : Bool :=
  !i.voorInternationaleRechtsorde ||
    i.ingelicht.any fun d => decide (d < i.begin_) || (i.dwingendeRedenen && i.zoSpoedigMogelijk)

/-- Anders dan bij een oorlogsverklaring vraagt art. 100 geen toestemming, alleen inlichtingen. Verdediging van het Koninkrijk zelf
valt buiten het artikel. -/
example : art100_nageleefd ⟨true, 100, some 99, false, false⟩ = true ∧
    art100_nageleefd ⟨true, 100, none, true, true⟩ = false ∧ art100_nageleefd ⟨false, 100, none, false, false⟩ = true := by
  decide

/-! ## Art. 97–99a: krijgsmacht en dienstplicht -/

/-- Art. 97 lid 1: waarvoor er een krijgsmacht is. -/
@[artikel "97" 1]
inductive Krijgsmachttaak where
  | verdediging | beschermingBelangenKoninkrijk | internationaleRechtsorde
  deriving DecidableEq, Repr

/-- Art. 97 lid 1 en 100 lid 1: alleen voor de derde taak geldt de inlichtingenplicht van art. 100. -/
@[artikel "97" 1, artikel "100" 1]
def Krijgsmachttaak.inlichtenVooraf : Krijgsmachttaak → Bool
  | .internationaleRechtsorde => true
  | _ => false

/-- Art. 97 lid 2: "De regering heeft het oppergezag over de krijgsmacht." Niet de Koning alleen en niet een opperbevelhebber. -/
@[artikel "97" 2]
def art97_lid2_oppergezag : Adressaat := .regering

/-- Art. 98 lid 1: de krijgsmacht "bestaat uit vrijwillig dienenden en kan mede bestaan uit dienstplichtigen". Een krijgsmacht met
alleen dienstplichtigen mag dus niet. -/
@[artikel "98" 1]
def art98_lid1_samenstelling (vrijwilligers _dienstplichtigen : Nat) : Bool := decide (0 < vrijwilligers)

/-- Art. 98 lid 2 en 99: de wet regelt de dienstplicht, de opschorting van de oproeping en de vrijstelling wegens ernstige
gewetensbezwaren. -/
@[artikel "98" 2]
def art98_lid2_dienstplicht : Opdracht := ⟨.regelen, true⟩

@[inherit_doc art98_lid2_dienstplicht, artikel "99"]
def art99_vrijstelling : Opdracht := ⟨.regelen, true⟩

vereist KaderwetDienstplicht voor art98_lid2_dienstplicht omdat "de dienstplicht en de opschorting van de opkomst"
vereist WetGewetensbezwarenMilitaireDienst art "2" voor art99_vrijstelling omdat "wat ernstige gewetensbezwaren zijn"

/-- Art. 99a: "Volgens bij de wet te stellen regels kunnen plichten worden opgelegd ten behoeve van de civiele verdediging." -/
@[artikel "99a"]
def art99a_civieleVerdediging : Opdracht := ⟨.regelen, false⟩

/-- Het verschil: de dienstplicht moet geregeld zijn, plichten voor civiele verdediging mogen er komen. Voor die laatste noemt de
Grondwet geen vrijstelling wegens gewetensbezwaren. -/
theorem art98_99a : art98_lid2_dienstplicht.nageleefd none = false ∧ art99a_civieleVerdediging.nageleefd none = true := by
  decide

end Wetgeving.Grondwet
