import Wetgeving.Rijk.WetNationaleOmbudsman.H02.Ambt

/-!
# Wet Nationale ombudsman, art. 9–11: substituten, vervanging en bureau

Bron: BWBR0003372, toestand 2022-07-01.
<https://wetten.overheid.nl/BWBR0003372/2022-07-01>
-/

namespace Wetgeving.WetNationaleOmbudsman

/-! ## Benoeming en duur (art. 9 lid 1–3) -/

/-- Een voorgenomen benoeming van een substituut-ombudsman (art. 9 lid 1 en 3). -/
@[artikel "9" 1, artikel "9" 3]
structure Substituutbenoeming where
  door : Grondwet.Beslisser
  opVerzoekVanOmbudsman : Bool
  /-- De namen in de aanbeveling van de ombudsman, als nummers. -/
  namen : List Nat
  herbenoeming : Bool := false
  /-- Lid 3: de Kamer laat de aanbeveling bij een herbenoeming achterwege. -/
  aanbevelingOvergeslagen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 9 lid 1 en 3: is de benoeming geldig? De aanbeveling bevat "ten minste drie personen". -/
@[artikel "9" 1, artikel "9" 3]
def Substituutbenoeming.geldig (b : Substituutbenoeming) : Bool :=
  b.door == .tweedeKamer && b.opVerzoekVanOmbudsman && (decide (3 ≤ b.namen.eraseDups.length) || (b.herbenoeming && b.aanbevelingOvergeslagen))

/-- **De Kamer kan de ombudsman geen substituut opdringen**: zonder zijn verzoek is er geen benoeming, ook geen herbenoeming. -/
theorem substituut_alleenOpVerzoek (b : Substituutbenoeming) : { b with opVerzoekVanOmbudsman := false }.geldig = false ∧ { b with door := .regering }.geldig = false ∧
    Substituutbenoeming.geldig ⟨.tweedeKamer, true, [1, 2, 3], false, false⟩ = true ∧ Substituutbenoeming.geldig ⟨.tweedeKamer, true, [1, 2], false, true⟩ = false ∧
      Substituutbenoeming.geldig ⟨.tweedeKamer, true, [], true, true⟩ = true := by
  refine ⟨by simp [Substituutbenoeming.geldig], by simp [Substituutbenoeming.geldig], by decide, by decide, by decide⟩

/-- Art. 9 lid 1, derde zin: voor welke functies moet de ombudsman zo spoedig mogelijk een verzoek doen, omdat er niemand voor is aangewezen? -/
@[artikel "9" 1]
def ontbrekendeFuncties (substituten : List (Option Functie)) : List Functie := [.kinderombudsman, .veteranenombudsman].filter fun f => !substituten.contains (some f)

/-- **De twee functies vragen twee mensen**: één substituut is hooguit een van beide. -/
theorem functies_tweeSubstituten (s : Option Functie) : ontbrekendeFuncties [s] ≠ [] ∧ ontbrekendeFuncties [] = [.kinderombudsman, .veteranenombudsman] ∧
    ontbrekendeFuncties [some .veteranenombudsman, some .kinderombudsman] = [] := by
  rcases s with _ | (_ | _) <;> decide

/-- Art. 9 lid 2: tot wanneer een substituut is benoemd: de ambtstermijn van de ombudsman op wiens verzoek dat gebeurde, "vermeerderd met een jaar". Interpretatiekeuze: het jaar komt na het einde
van die termijn. De andere lezing, zeven jaar vanaf de eigen benoeming, staat in `eindeSubstituut_zevenJaar`. -/
@[artikel "9" 2]
def eindeSubstituut (benoemingOmbudsman : Datum) : Datum := (benoemingOmbudsman.plusJaren benoemingsduur).plusJaren 1

/-- De andere lezing van art. 9 lid 2: de duur van de termijn (zes jaar) plus een jaar, gerekend vanaf de benoeming van de substituut. -/
@[artikel "9" 2]
def eindeSubstituut_zevenJaar (benoemingSubstituut : Datum) : Datum := benoemingSubstituut.plusJaren (benoemingsduur + 1)

/-- **Een vertrekkende ombudsman laat zijn substituten een jaar achter**, zodat er iemand is om waar te nemen. De twee lezingen lopen uiteen zodra de substituut later begint dan de ombudsman. -/
theorem eindeSubstituut_jaarLanger : let b : Datum := ⟨2027, 1, 1⟩
    b.plusJaren benoemingsduur = ⟨2033, 1, 1⟩ ∧ eindeSubstituut b = ⟨2034, 1, 1⟩ ∧ eindeSubstituut_zevenJaar b = eindeSubstituut b ∧
      eindeSubstituut_zevenJaar ⟨2030, 1, 1⟩ = ⟨2037, 1, 1⟩ := by decide

/-- In welk jaar ook: de substituut blijft langer dan de termijn van zijn ombudsman. -/
theorem eindeSubstituut_later (b : Datum) : (b.plusJaren benoemingsduur).jaar < (eindeSubstituut b).jaar := by
  simp only [eindeSubstituut, Datum.plusJaren, Datum.plusMaanden]; omega

/-! ## Wat voor een substituut geldt (art. 9 lid 4–6) -/

/-- Wat de ombudsman doet, met de bepaling. -/
@[artikel "9" 4, artikel "9" 5, artikel "9" 6]
inductive Handeling where
  /-- Art. 9:30–9:34 Awb: horen, inlichtingen en stukken vragen, een onderzoek ter plaatse. -/
  | onderzoeken
  /-- Art. 15: laten voorleiden door de openbare macht. -/
  | latenVoorleiden
  /-- Art. 9:27 Awb: het oordeel en een aanbeveling. -/
  | oordelen
  /-- Art. 9:35 Awb: de bevindingen voorleggen. -/
  | bevindingenVoorleggen
  /-- Art. 9:36 Awb: het rapport. -/
  | rapporteren
  /-- Art. 16 lid 3: vertegenwoordigende organen dadelijk inlichten. -/
  | dadelijkInlichten
  /-- Art. 16 lid 1: het jaarverslag. -/
  | jaarverslag
  /-- Art. 9 lid 5. -/
  | werkVerdelen
  deriving DecidableEq, Repr

/-- Art. 9 lid 4 en 6: mag een substituut dit? `bepaald`: de ombudsman heeft bepaald dat deze bevoegdheid ook door de substituut wordt uitgeoefend. -/
@[artikel "9" 4, artikel "9" 5, artikel "9" 6]
def Handeling.doorSubstituut (h : Handeling) (bepaald : Bool) : Bool := match h with
  | .onderzoeken | .latenVoorleiden => true
  | .oordelen | .bevindingenVoorleggen | .rapporteren | .dadelijkInlichten => bepaald
  | .jaarverslag | .werkVerdelen => false

/-- **Een substituut mag uit zichzelf wel onderzoeken, maar niet oordelen.** Hij kan iemand laten voorleiden door de politie; voor een rapport moet de ombudsman hem eerst aanwijzen. -/
theorem substituut_onderzoektMaarOordeeltNiet (h : Handeling) : (h.doorSubstituut false = true ↔ h = .onderzoeken ∨ h = .latenVoorleiden) ∧
    (h.doorSubstituut true = false ↔ h = .jaarverslag ∨ h = .werkVerdelen) := by cases h <;> decide

/-- Welke artikelen van deze wet overeenkomstig gelden voor een substituut (art. 9 lid 4), op nummer. -/
@[artikel "9" 4]
def geldtVoorSubstituut (nr : Nat) : Bool := (decide (3 ≤ nr) && decide (nr ≤ 8)) || nr == 15

/-- **Ontslag, non-activiteit, nevenfuncties, pensioen en eed zijn gelijk; alleen de benoeming (art. 2) is anders geregeld.** -/
theorem geldtVoorSubstituut_iff (nr : Nat) : geldtVoorSubstituut nr = true ↔ nr ∈ [3, 4, 5, 6, 7, 8, 15] := by
  simp only [geldtVoorSubstituut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false]; omega

/-! ## Vervanging en waarneming (art. 2 lid 5 en 10) -/

/-- Waarom de ombudsman, Kinderombudsman of Veteranenombudsman er niet is. -/
@[artikel "2" 5, artikel "10" 1, artikel "10" 2, artikel "10" 3]
inductive Uitval where
  /-- Lid 1 en 2: tijdelijk niet in staat, ook door non-activiteit. -/
  | tijdelijk
  /-- Lid 3 en 4: overleden of ontslagen. -/
  | overledenOfOntslagen
  /-- Art. 2 lid 5: de Kamer komt niet op tijd tot een benoeming. -/
  | geenOpvolgerBenoemd
  deriving DecidableEq, Repr

/-- Wie invalt. -/
@[artikel "10"]
inductive Invaller where
  /-- Een substituut, volgens de regeling van de ombudsman zelf (lid 1). -/
  | substituutVolgensRegeling
  /-- Een substituut, door de Tweede Kamer (lid 3). -/
  | substituutDoorKamer
  /-- Iemand die de Tweede Kamer aanwijst (lid 2 en 4, en art. 2 lid 5). -/
  | doorKamer
  deriving DecidableEq, Repr

@[artikel "2" 5, artikel "10" 1, artikel "10" 2, artikel "10" 3, artikel "10" 4]
def Uitval.invaller (u : Uitval) (substituutBeschikbaar : Bool) : Invaller := match u, substituutBeschikbaar with
  | .tijdelijk, true => .substituutVolgensRegeling
  | .overledenOfOntslagen, true => .substituutDoorKamer
  | _, _ => .doorKamer

/-- **Voor een griepje heeft de ombudsman de Kamer niet nodig, zolang er een substituut is.** Bij overlijden of ontslag beslist altijd de Kamer. -/
theorem invaller_zonderKamer (u : Uitval) (s : Bool) : u.invaller s = .substituutVolgensRegeling ↔ u = .tijdelijk ∧ s = true := by cases u <;> cases s <;> decide

/-- Art. 10 lid 2 en 5: tijdelijke vervanging eindigt zodra de ambtsdrager weer in staat is
het ambt te vervullen. Bij vervanging wegens non-activiteit moet die non-activiteit eindigen.
Een waarneming eindigt zodra de opvolger in functie is. -/
@[artikel "10" 2, artikel "10" 5, artikel "2" 5]
def Uitval.invallenVoorbij (u : Uitval) (weerInStaat nieuweInFunctie : Bool)
    (nonActiviteitVoorbij : Option Bool := none) : Bool :=
  if u = .tijdelijk then nonActiviteitVoorbij.getD weerInStaat else nieuweInFunctie

/-- Een benoeming alleen doet de waarneming nog voortduren. -/
theorem invallen_tot (u : Uitval) (h : u ≠ .tijdelijk) (w n : Bool) :
    u.invallenVoorbij w n = n ∧ Uitval.tijdelijk.invallenVoorbij w n = w := by
  simp [Uitval.invallenVoorbij, h]

/-- Herstel beëindigt de vervanging wegens ziekte. Bij non-activiteit telt het
einde van de non-activiteit, ook als de ambtsdrager intussen weer in staat is terug te keren. -/
theorem invallen_nonActiviteit (n : Bool) :
    Uitval.tijdelijk.invallenVoorbij true n none = true ∧
    Uitval.tijdelijk.invallenVoorbij true n (some false) = false ∧
    Uitval.tijdelijk.invallenVoorbij false n (some true) = true := by cases n <;> decide

/-- De uitzonderingen van art. 10 lid 6, als artikel, lid en zin. Bij een ontbrekend lid
of ontbrekende zin gaat het om dat hele artikel respectievelijk lid. -/
@[artikel "10" 6]
def nietVoorInvaller : List (String × Option Nat × Option Nat) :=
  [("2", some 2, some 2), ("2", some 3, none), ("2", some 4, none),
   ("3", some 1, none), ("6", none, none), ("9", none, none)]

/-- Art. 10 lid 6 en art. 2 lid 5: voor de door de Kamer aangewezen invaller
gelden de uitdrukkelijk genoemde uitzonderingen. -/
@[artikel "10" 6, artikel "2" 5]
def Invaller.bepalingGeldt (i : Invaller) (artikel : String) (lid : Option Nat)
    (zin : Option Nat := none) : Bool :=
  !(i == .doorKamer && (nietVoorInvaller.contains (artikel, lid, zin) ||
    nietVoorInvaller.contains (artikel, lid, none) || nietVoorInvaller.contains (artikel, none, none)))

/-- Art. 3 lid 1 met art. 10 lid 6: de dag waarop een invaller wegens leeftijd moet stoppen; `none`: er is geen grens. -/
@[artikel "3" 1, artikel "10" 6]
def Invaller.leeftijdsontslag (i : Invaller) (geboren : Datum) : Option Datum :=
  if i.bepalingGeldt "3" (some 1) then some (WetNationaleOmbudsman.leeftijdsontslag geboren) else none

/-- **Een oud-ombudsman van tachtig kan het ambt waarnemen; een substituut van zeventig niet.** De andere ontslaggronden, de nevenfuncties en de eed gelden wel voor elke invaller. -/
theorem invaller_leeftijd (i : Invaller) (g : Datum) : (i.leeftijdsontslag g = none ↔ i = .doorKamer) ∧ i.bepalingGeldt "3" (some 2) = true ∧ i.bepalingGeldt "4" none = true ∧
    i.bepalingGeldt "5" none = true ∧ i.bepalingGeldt "8" none = true := by
  cases i <;> refine ⟨?_, by decide, by decide, by decide, by decide⟩ <;> simp [Invaller.leeftijdsontslag, Invaller.bepalingGeldt, nietVoorInvaller]

/-- Voor een invaller die de Kamer zelf aanwijst vervallen de bevoegdheden uit art. 9
en de tweede volzin van art. 2 lid 2. De eerste volzin van dat lid blijft gelden. -/
theorem invaller_zonderArt9 (i : Invaller) :
    (i.bepalingGeldt "9" (some 5) = false ↔ i = .doorKamer) ∧
    (i.bepalingGeldt "9" (some 6) = false ↔ i = .doorKamer) ∧
    (i.bepalingGeldt "6" none = !(pensioenAls (i == .doorKamer)).isNone) ∧
    i.bepalingGeldt "2" (some 1) = true ∧
    i.bepalingGeldt "2" (some 2) (some 1) = true ∧
    (i.bepalingGeldt "2" (some 2) (some 2) = false ↔ i = .doorKamer) ∧
    (∀ l ∈ [3, 4], (i.bepalingGeldt "2" (some l) = false ↔ i = .doorKamer)) := by cases i <;> decide

/-- Art. 10 lid 7: alleen voor de door de Kamer aangewezen invaller gaat een betrekking uit
art. 5 lid 1 onder b of c tijdens het invallen van rechtswege op non-actief, zonder bezoldiging. -/
@[artikel "10" 7]
def Betrekking.rustVoorInvaller (b : Betrekking) (i : Invaller) : Bool :=
  i == .doorKamer && (b.onderdeel == some 'b' || b.onderdeel == some 'c')

/-- Een aangewezen invaller uit de rijksdienst kan zijn baan laten rusten.
Voor substituten die als zodanig invallen geldt de automatische non-activiteit niet. -/
theorem invaller_betrekking (b : Betrekking) (h : b.onderdeel.isSome = true) :
    (b.rustVoorInvaller .doorKamer = false ↔ b = .gekozenLid ∨ b = .advocaat ∨ b = .notaris) ∧
    b.rustVoorInvaller .substituutVolgensRegeling = false ∧
    b.rustVoorInvaller .substituutDoorKamer = false := by
  rcases b with _ | (_ | _) | _ | _ | _ | _ <;> revert h <;> decide

/-! ## Het bureau (art. 11) -/

/-- Een besluit over een medewerker van het bureau (art. 11 lid 2 en 3). -/
@[artikel "11" 1, artikel "11" 2, artikel "11" 3]
inductive Personeelsbesluit where
  | aangaan
  /-- `dringendeReden`: de ombudsman zegt op grond van art. 7:677 BW onmiddellijk op. -/
  | beeindigen (dringendeReden : Bool)
  deriving DecidableEq, Repr

vereist BurgerlijkWetboek art "7:677" voor Personeelsbesluit omdat "art. 11 lid 2: opzegging wegens een dringende reden"

/-- Art. 11 lid 2 en 3: is een koninklijk besluit op voordracht van de ombudsman nodig? `uitgezonderd`: een koninklijk besluit zondert dit geval uit. -/
@[artikel "11" 2, artikel "11" 3]
def Personeelsbesluit.koninklijkBesluitNodig (p : Personeelsbesluit) (uitgezonderd : Bool) : Bool := !uitgezonderd && p != .beeindigen true

/-- Art. 11 lid 2 en 17: is het koninklijk besluit in orde? De ombudsman draagt de persoon voor; de minister van Binnenlandse Zaken en Koninkrijksrelaties draagt het besluit voor. -/
@[artikel "11" 2, artikel "17"]
def personeelsKBInOrde (voordrachtOmbudsman voordrachtMinisterBZK : Bool) : Bool := voordrachtOmbudsman && voordrachtMinisterBZK

/-- **De regering kan de ombudsman geen medewerker geven of afnemen zonder zijn voordracht. Ontslag op staande voet doet hij zelf.** -/
theorem bureau_nooitZonderOmbudsman (p : Personeelsbesluit) (m : Bool) : personeelsKBInOrde false m = false ∧ personeelsKBInOrde true false = false ∧ personeelsKBInOrde true true = true ∧
    (p.koninklijkBesluitNodig false = false ↔ p = .beeindigen true) ∧ p.koninklijkBesluitNodig true = false := by
  rcases p with _ | (_ | _) <;> cases m <;> decide

/-- Art. 11 lid 4 en 5: welke arbeidsvoorwaarde geldt: die van de laatste cao voor rijksambtenaren, of een andere die op verzoek van de ombudsman in die cao staat. -/
@[artikel "11" 4, artikel "11" 5]
def arbeidsvoorwaarde {V : Type} (caoRijk : V) (eigenInCao : Option V) (opVerzoekOmbudsman : Bool) : V := if opVerzoekOmbudsman then eigenInCao.getD caoRijk else caoRijk

/-- Een afwijking voor het bureau werkt alleen als de ombudsman erom vroeg én zij in de cao kwam. -/
theorem arbeidsvoorwaarde_afwijking {V : Type} (c e : V) : arbeidsvoorwaarde c (some e) true = e ∧ arbeidsvoorwaarde c (some e) false = c ∧ arbeidsvoorwaarde c none true = c := ⟨rfl, rfl, rfl⟩

end Wetgeving.WetNationaleOmbudsman
