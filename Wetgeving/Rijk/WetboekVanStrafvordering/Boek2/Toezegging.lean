import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, art. 226g–226l: afspraken met getuigen en getuigenbescherming

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.

Deze module gebruikt alleen lichte onderdelen, omdat art. 44a en 192 van het Wetboek van Strafrecht op art. 226h en 226k rusten.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Met wie de officier een afspraak maakt (art. 226g en 226k). -/
@[artikel "226g" 1, artikel "226k" 1]
inductive Afspraakgetuige where
  /-- Een verdachte: strafvermindering volgens art. 44a Sr in zijn eigen zaak. -/
  | verdachte
  /-- Een veroordeelde: een positief advies bij een gratieverzoek, tot vermindering met hoogstens de helft. -/
  | veroordeelde
  deriving DecidableEq, Repr

/-- Een voorgenomen afspraak (art. 226g). -/
@[artikel "226g"]
structure Getuigenafspraak where
  getuige : Afspraakgetuige
  /-- Het misdrijf waarover hij zal verklaren. -/
  feit : Feit
  georganiseerd : Bool
  ernstigeInbreuk : Bool
  /-- Lid 2 onder a–d: op schrift, met misdrijven, eigen feiten, voorwaarden en toezegging. -/
  opSchrift : Bool
  /-- Lid 2 onder b: de feiten waarvoor de getuige zelf wordt vervolgd zijn omschreven. -/
  eigenFeitenOmschreven : Bool := true
  /-- Er wordt niets anders toegezegd dan art. 44a lid 2 Sr (of het gratieadvies) toelaat. -/
  alleenToegestaneToezegging : Bool
  /-- Art. 226h lid 2: de rechter-commissaris heeft de getuige gehoord. -/
  gehoord : Bool
  /-- Art. 226h lid 3: de rechter-commissaris oordeelt de afspraak rechtmatig. -/
  rechtmatigGeoordeeld : Bool
  deriving DecidableEq, Repr

/-- Art. 226g lid 1: gaat het om een misdrijf waarvoor een afspraak mag? Een misdrijf van art. 67 lid 1 in georganiseerd verband met een ernstige
inbreuk op de rechtsorde, of een misdrijf waarop acht jaar of meer staat. -/
@[artikel "226g" 1]
def Getuigenafspraak.misdrijfToegelaten (a : Getuigenafspraak) : Bool :=
  (a.feit.voorlopigeHechtenis && a.georganiseerd && a.ernstigeInbreuk) || a.feit.jarenOfMeer 8

/-- Art. 226g lid 2 en 3, 226h lid 2 en 3 en 226k: komt de afspraak tot stand? Bij een veroordeelde vervalt de eis dat zijn eigen feiten zijn
omschreven (art. 226k lid 2). -/
@[artikel "226g" 1, artikel "226g" 2, artikel "226g" 3, artikel "226h" 2, artikel "226h" 3, artikel "226k" 1, artikel "226k" 2]
def Getuigenafspraak.totStand (a : Getuigenafspraak) : Bool :=
  a.misdrijfToegelaten && a.opSchrift && (a.eigenFeitenOmschreven || a.getuige == .veroordeelde) && a.alleenToegestaneToezegging &&
    a.gehoord && a.rechtmatigGeoordeeld

/-- **Koppelpunt art. 44a en 192 Sr.** Art. 226h lid 3 en 226k lid 1: de rechter-commissaris beoordeelt de rechtmatigheid; pas door zijn oordeel
komt de afspraak tot stand. -/
@[artikel "226h" 3, artikel "226k" 1]
def art226h_lid3_totStand (rechtmatigGeoordeeld : Bool) : Bool := rechtmatigGeoordeeld

theorem Getuigenafspraak.zonderRechter (a : Getuigenafspraak) (h : a.totStand = true) : art226h_lid3_totStand a.rechtmatigGeoordeeld = true := by
  simp only [Getuigenafspraak.totStand, Bool.and_eq_true] at h; exact h.2

/-- Art. 226g lid 4: andere afspraken die voor de zaak van belang kunnen zijn, komen in een proces-verbaal in het dossier. -/
@[artikel "226g" 4]
def art226g_melden (afspraakVanLid1 vanBetekenis : Bool) : Bool := !afspraakVanLid1 && vanBetekenis

/-- Art. 226h lid 1 en 4: de getuige kan een advocaat krijgen, en stukken over de afspraak gaan pas in het dossier als zij rechtmatig is geoordeeld.
Mislukt de afspraak, dan hoort de verdachte er langs deze weg nooit van. -/
@[artikel "226h" 1, artikel "226h" 4]
def art226h_stukkenVoegen (rechtmatigGeoordeeld : Bool) : Bool := rechtmatigGeoordeeld

/-- Art. 226i: beroep. Alleen tegen het oordeel dat de afspraak onrechtmatig is, alleen voor de officier, binnen veertien dagen na dagtekening; geen
cassatie. De getuige zelf staat met lege handen. -/
@[artikel "226i" 1, artikel "226i" 2, artikel "226i" 3]
def art226i_beroepTot (dagtekening : Dag) (rechtmatig doorOfficier : Bool) : Option Dag :=
  if !rechtmatig && doorOfficier then some (uitersteDag dagtekening 14) else none

/-- Art. 226j lid 1–2: na de afspraak wordt de getuige gehoord, maar nooit als bedreigde getuige. -/
@[artikel "226j" 1, artikel "226j" 2]
def art226j_alsBedreigdeGetuige : Bool := false

/-- Art. 226j lid 3 en 4: de verdachte hoort van de afspraak zodra het onderzoek het toelaat; de naam kan tijdelijk verborgen blijven, uiterlijk tot
het einde van het onderzoek door de rechter-commissaris. Beschermingsmaatregelen worden niet gemeld. -/
@[artikel "226j" 3, artikel "226j" 4]
def art226j_naamBekend (onderzoekRCBeeindigd bevelVerborgen : Bool) : Bool := onderzoekRCBeeindigd || !bevelVerborgen

/-- Voor wie de minister beschermingsmaatregelen kan treffen (art. 226l lid 1 en 2). -/
@[artikel "226l" 1, artikel "226l" 2]
inductive BeschermdPersoon where
  /-- Bedreigde of afgeschermde getuige, of getuige met een afspraak (art. 226a, 226g, 226k, 226m). -/
  | getuige
  /-- Iemand die politie of justitie hielp. -/
  | medewerker (dringendeNoodzaakDoorMedewerking : Bool)
  | ander
  deriving DecidableEq, Repr

@[artikel "226l" 1, artikel "226l" 2]
def BeschermdPersoon.beschermbaar : BeschermdPersoon → Bool
  | .getuige => true
  | .medewerker noodzaak => noodzaak
  | .ander => false

/-- Art. 226l lid 3–7: aangewezen ambtenaren vragen medewerking aan een ieder; wie weigert, kan een vordering van de officier krijgen. Die kan niet aan
de verdachte, en verschoners (art. 96a lid 3) hoeven niet. Wettelijke belemmeringen voor de medewerking gelden niet, en de aangesprokene zwijgt. -/
@[artikel "226l" 3, artikel "226l" 4, artikel "226l" 5, artikel "226l" 6, artikel "226l" 7]
def art226l_verplicht (medewerkingGeweigerd vorderingOfficier verdachte vrijgesteld : Bool) : Bool :=
  medewerkingGeweigerd && vorderingOfficier && !verdachte && !vrijgesteld

end Wetgeving.WetboekVanStrafvordering
