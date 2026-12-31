import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Rechtspersonen

/-!
# Burgerlijk Wetboek Boek 2: de rechtsvormen (art. 2:3, 2:53, 2:64 en 2:175)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

De vereniging (2:26) en de stichting (2:285) staan in `Boek2/Rechtspersonen.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De rechtsvormen waarin iemand een onderneming kan hebben. Kerkgenootschappen (2:2) en de overheid (2:1) staan er niet bij. -/
inductive Rechtsvorm where
  | vereniging | cooperatie | onderlingeWaarborgmaatschappij | naamlozeVennootschap | beslotenVennootschap | stichting
  /-- Een maatschap, vennootschap onder firma of commanditaire vennootschap. -/
  | personenvennootschap
  /-- Een mens met een eigen zaak. -/
  | natuurlijkPersoon
  deriving DecidableEq, Repr

/-- Art. 2:3: verenigingen, coöperaties, onderlinge waarborgmaatschappijen, nv's, bv's en stichtingen "bezitten rechtspersoonlijkheid". -/
@[artikel "2:3"]
def art2_3_rechtspersoon : Rechtsvorm → Bool
  | .personenvennootschap | .natuurlijkPersoon => false
  | _ => true

/-! ## Coöperatie en onderlinge waarborgmaatschappij (art. 2:53) -/

/-- Wie het bedrijf uitoefent waarin een vereniging met haar leden overeenkomsten sluit. -/
@[artikel "2:53" 1, artikel "2:53" 2]
inductive Bedrijfsuitoefening where
  /-- "in het bedrijf dat zij … uitoefent" -/
  | zelf
  /-- "of doet uitoefenen" (alleen lid 1). -/
  | doorAnder
  | geen
  deriving DecidableEq, Repr

/-- Wat een vereniging volgens haar statuten voor haar leden doet. -/
@[artikel "2:53" 1, artikel "2:53" 2]
structure Ledenbedrijf where
  /-- Zij voorziet "in bepaalde stoffelijke behoeften van haar leden". -/
  stoffelijkeBehoeften : Bool
  /-- Dat doet zij "krachtens overeenkomsten … met hen gesloten". -/
  overeenkomstenMetLeden : Bool
  /-- Die overeenkomsten zijn verzekeringen. -/
  verzekering : Bool
  /-- Het bedrijf dat daarvoor ten behoeve van de leden wordt uitgeoefend. -/
  bedrijf : Bedrijfsuitoefening
  deriving DecidableEq, Repr

/-- Art. 2:53 lid 1, tweede zin: het doel van een coöperatie. Zij kan het bedrijf ook door een ander laten uitoefenen. -/
@[artikel "2:53" 1]
def Ledenbedrijf.cooperatiedoel (b : Ledenbedrijf) : Bool := b.stoffelijkeBehoeften && b.overeenkomstenMetLeden && !b.verzekering && b.bedrijf != .geen

/-- Art. 2:53 lid 2, tweede zin: het doel van een onderlinge waarborgmaatschappij: het verzekeringsbedrijf "dat zij … uitoefent", dus zelf. -/
@[artikel "2:53" 2]
def Ledenbedrijf.onderlingedoel (b : Ledenbedrijf) : Bool := b.overeenkomstenMetLeden && b.verzekering && b.bedrijf == .zelf

/-- Art. 2:53 lid 1: "een bij notariële akte als coöperatie opgerichte vereniging". `alsZodanig`: de akte noemt haar een coöperatie. -/
@[artikel "2:53" 1]
def art2_53_lid1_cooperatie (o : Organisatie) (alsZodanig : Bool) (b : Ledenbedrijf) : Bool :=
  o.heeftLeden && o.meerzijdigOpgericht && o.notarieleAkte && alsZodanig && b.cooperatiedoel

/-- Art. 2:53 lid 2: "een bij notariële akte als onderlinge waarborgmaatschappij opgerichte vereniging". -/
@[artikel "2:53" 2]
def art2_53_lid2_onderlinge (o : Organisatie) (alsZodanig : Bool) (b : Ledenbedrijf) : Bool :=
  o.heeftLeden && o.meerzijdigOpgericht && o.notarieleAkte && alsZodanig && b.onderlingedoel

/-- Art. 2:53 lid 3 en 4: mag zij ook met anderen dan leden zulke overeenkomsten sluiten? Een onderlinge alleen als "iedere verplichting van leden of oud-leden
om in de tekorten bij te dragen is uitgesloten". De leden mogen niet bijzaak worden. -/
@[artikel "2:53" 3, artikel "2:53" 4]
def art2_53_lid3_ookMetAnderen (inStatuten onderlinge ledenDragenBij oudLedenDragenBij ledenOndergeschikt : Bool) : Bool :=
  inStatuten && !(onderlinge && (ledenDragenBij || oudLedenDragenBij)) && !ledenOndergeschikt

/-- **Een coöperatie is geen gewone vereniging en ook geen onderlinge.** Art. 2:26 lid 1 sluit het doel van art. 2:53 uit. -/
theorem art2_53_sluitUit (o : Organisatie) (z z' : Bool) (b : Ledenbedrijf) (hd : o.doelVanCooperatieOfOnderlinge = (b.cooperatiedoel || b.onderlingedoel))
    (h : art2_53_lid1_cooperatie o z b = true) : art2_26_vereniging o = false ∧ art2_53_lid2_onderlinge o z' b = false ∧ art2_285_stichting o = false := by
  obtain ⟨s, c, v, w⟩ := b
  simp only [art2_53_lid1_cooperatie, Ledenbedrijf.cooperatiedoel, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp_all [art2_26_vereniging, art2_53_lid2_onderlinge, art2_285_stichting, Ledenbedrijf.cooperatiedoel, Ledenbedrijf.onderlingedoel]

/-- **Een coöperatie mag het werk uitbesteden, een onderlinge moet zelf verzekeren.** Alleen lid 1 zegt "of doet uitoefenen". -/
theorem art2_53_uitbesteden : (Ledenbedrijf.mk true true false .doorAnder).cooperatiedoel = true ∧ (Ledenbedrijf.mk true true false .geen).cooperatiedoel = false ∧
    (Ledenbedrijf.mk true true true .doorAnder).onderlingedoel = false ∧ (Ledenbedrijf.mk true true true .zelf).onderlingedoel = true := by decide

/-- **Wie zijn leden of oud-leden kan laten bijbetalen, verzekert geen buitenstaanders.** Voor een coöperatie maakt die bijdrageplicht niet uit. -/
theorem art2_53_lid3_bijdrageplicht (s l o : Bool) : art2_53_lid3_ookMetAnderen s true true l o = false ∧ art2_53_lid3_ookMetAnderen s true l true o = false ∧
    art2_53_lid3_ookMetAnderen true true false false false = true ∧ art2_53_lid3_ookMetAnderen true false true true false = true := by
  cases s <;> cases l <;> cases o <;> decide

/-! ## Naamloze en besloten vennootschap (art. 2:64 en 2:175) -/

/-- De feiten over een vennootschap met aandelen. -/
@[artikel "2:64" 1, artikel "2:175" 1]
structure Aandelenvennootschap where
  /-- Opgericht bij notariële akte (lid 2 van beide artikelen). -/
  notarieleAkte : Bool
  /-- Het kapitaal is verdeeld in overdraagbare aandelen. -/
  overdraagbareAandelen : Bool
  /-- De statuten noemen een maatschappelijk kapitaal. -/
  maatschappelijkKapitaal : Bool
  /-- Alle aandelen staan op naam. -/
  opNaam : Bool
  /-- Ten minste één aandeel is van een ander dan, en niet voor rekening van, de vennootschap of een dochter. -/
  aandeelBijAnder : Bool
  /-- Aan zo'n aandeel zit ook stemrecht vast. -/
  stemrechtBijAnder : Bool
  deriving DecidableEq, Repr

/-- Art. 2:64 lid 2 en 2:175 lid 2, tweede zin: de akte is getekend "door iedere oprichter en door ieder die blijkens deze akte een
of meer aandelen neemt". Personen zijn nummers; er is ten minste één oprichter. -/
@[artikel "2:64" 2, artikel "2:175" 2]
def akteDoorIederGetekend (oprichters nemers getekend : List Nat) : Bool :=
  !oprichters.isEmpty && (oprichters ++ nemers).all getekend.contains

/-- Art. 2:64: de naamloze vennootschap is "een rechtspersoon met een in overdraagbare aandelen verdeeld maatschappelijk kapitaal". -/
@[artikel "2:64" 1, artikel "2:64" 2]
def art2_64_nv (v : Aandelenvennootschap) : Bool := v.notarieleAkte && v.overdraagbareAandelen && v.maatschappelijkKapitaal && v.aandeelBijAnder

/-- Art. 2:175: de besloten vennootschap is "een rechtspersoon met een in een of meer overdraagbare aandelen verdeeld kapitaal". De aandelen staan
op naam en ten minste één aandeel met stemrecht is van een ander. -/
@[artikel "2:175" 1, artikel "2:175" 2]
def art2_175_bv (v : Aandelenvennootschap) : Bool :=
  v.notarieleAkte && v.overdraagbareAandelen && v.opNaam && v.aandeelBijAnder && v.stemrechtBijAnder

/-- **Een bv kan zonder maatschappelijk kapitaal, een nv kan met aandelen aan toonder.** Andersom kan het geen van beide. -/
theorem art2_64_175_verschil : let v : Aandelenvennootschap := ⟨true, true, true, true, true, true⟩
    art2_175_bv { v with maatschappelijkKapitaal := false } = true ∧ art2_64_nv { v with maatschappelijkKapitaal := false } = false ∧
    art2_64_nv { v with opNaam := false } = true ∧ art2_175_bv { v with opNaam := false } = false := by decide

/-- **Heeft alleen de bv zelf nog stemrecht, dan voldoet zij niet; een nv in die toestand wel.** Art. 2:64 vraagt niet dat het aandeel van een ander
stemrecht geeft. -/
theorem art2_175_stemrecht (v : Aandelenvennootschap) (h : v.stemrechtBijAnder = false) : art2_175_bv v = false ∧
    art2_64_nv ⟨true, true, true, true, true, false⟩ = true := by simp [art2_175_bv, art2_64_nv, h]

/-- Art. 2:64 lid 1 en 2:175 lid 1: wat een aandeelhouder nog kwijt kan zijn aan een verlies: hooguit wat hij op zijn aandelen moet storten en nog niet
heeft gestort. Een afspraak in de statuten van een bv (art. 2:192) blijft hier buiten. -/
@[artikel "2:64" 1, artikel "2:175" 1]
def aandeelhouderDraagtBij (teStorten gestort verlies : Nat) : Nat := min (teStorten - gestort) verlies

/-- **Wie zijn aandelen heeft volgestort, draagt niets meer bij in de verliezen**, hoe groot het verlies ook is. Een verplichting uit de statuten van een bv (art. 2:192) kan hij wel nog hebben. -/
theorem aandeelhouder_volgestort (s g v : Nat) (h : s ≤ g) : aandeelhouderDraagtBij s g v = 0 := by
  simp [aandeelhouderDraagtBij, Nat.sub_eq_zero_of_le h]

/-- Waarom een schuldeiser van de vennootschap een aandeelhouder zelf aanspreekt. -/
@[artikel "2:64" 1, artikel "2:175" 1]
inductive Aandeelhoudersgrond where
  /-- Alleen omdat hij aandelen heeft. -/
  | aandeelhouder
  /-- Een eigen grond, zoals een borgtocht of een onrechtmatige daad van hemzelf. -/
  | eigenGrond
  deriving DecidableEq, Repr

/-- Art. 2:64 lid 1 en 2:175 lid 1: "Een aandeelhouder is niet persoonlijk aansprakelijk voor hetgeen in naam van de vennootschap wordt
verricht". Uitkomst: wat de schuldeiser van een schuld van de vennootschap bij hem zelf kan halen. -/
@[artikel "2:64" 1, artikel "2:175" 1]
def Aandeelhoudersgrond.persoonlijkVerschuldigd (g : Aandeelhoudersgrond) (schuld : Nat) : Nat := if g == .eigenGrond then schuld else 0

/-- **De leverancier van de vennootschap kan niet bij de aandeelhouder aankloppen**, ook niet als die zijn aandelen nog moet volstorten; die
storting is hij aan de vennootschap verschuldigd. Wie borg staat, betaalt wel. -/
theorem aandeelhouder_nietPersoonlijk (s : Nat) : Aandeelhoudersgrond.aandeelhouder.persoonlijkVerschuldigd s = 0 ∧
    Aandeelhoudersgrond.eigenGrond.persoonlijkVerschuldigd s = s ∧ aandeelhouderDraagtBij 100 40 1000 = 60 := by
  simp [Aandeelhoudersgrond.persoonlijkVerschuldigd, aandeelhouderDraagtBij]

end Wetgeving.BurgerlijkWetboek
